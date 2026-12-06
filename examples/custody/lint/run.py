#!/usr/bin/env python3
"""Lint a standalone Lean 4.36 source and audit every declaration it contributes."""

import argparse
import concurrent.futures
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from review import hints


HERE = Path(__file__).resolve().parent
PINS = {
    "Mathlib": ("leanprover-community/mathlib4", "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"),
    "Batteries": ("leanprover-community/batteries", "b4b25a3886a16daacaf6615c2eea7170a6e8f458"),
    "ImportGraph": ("leanprover-community/import-graph", "8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0"),
}
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
STYLE = ("auxLemma", "style.maxHeartbeats", "style.multiGoal", "style.setOption", "style.show")
STYLE_IMPORTS = """import Mathlib.Tactic.Linter.DeprecatedSyntaxLinter
import Mathlib.Tactic.Linter.Multigoal
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Linter.SyntaxBased
import Batteries.Tactic.Lint
"""
DEFAULT_AXIOMS = ("propext", "Classical.choice", "Quot.sound")


def run(args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def linter_library(lean):
    manifest = (HERE / "modules.sha256").read_bytes()
    modules = [line.split() for line in manifest.decode().splitlines()]
    cache = Path(os.getenv("ETHPQ_LINT_CACHE", Path.home() / ".cache/ethpq-lint436")).resolve()
    cache.mkdir(parents=True, exist_ok=True)
    library = cache / hashlib.sha256(manifest).hexdigest()[:16]
    with (cache / "install.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if library.is_dir():
            return library
        with tempfile.TemporaryDirectory(dir=cache) as temp:
            root = Path(temp)
            lib = root / "lib"
            lib.mkdir()

            def fetch(entry):
                module, sha = entry
                repo, rev = PINS[module.split(".")[0]]
                path = Path(*module.split(".")).with_suffix(".lean")
                dest = root / "src" / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                url = f"https://raw.githubusercontent.com/{repo}/{rev}/{path.as_posix()}"
                run(["curl", "-fsSL", "--retry", "3", "--max-time", "90", "-o", dest, url])
                if hashlib.sha256(dest.read_bytes()).hexdigest() != sha:
                    raise ValueError(f"Checksum mismatch for {module}")
                return path

            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as workers:
                sources = list(workers.map(fetch, modules))
            for src in sources:
                output = (lib / src).with_suffix(".olean")
                output.parent.mkdir(parents=True, exist_ok=True)
                run([lean, "-R", root / "src", "-o", output, root / "src" / src],
                    env={**os.environ, "LEAN_PATH": str(lib)})
            lib.rename(library)
    return library


def checked_lean(args, cwd, env, source, verbose, insert_line=None):
    result = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    diagnostic = result.stdout
    if insert_line is not None:
        # Restore the original line numbers after inserting the extra imports.
        offset = STYLE_IMPORTS.count("\n")

        def original_location(match):
            line = int(match[1])
            if line >= insert_line + offset:
                line -= offset
            return f"{source}:{line}:"

        diagnostic = re.sub(r"(?:\S*/)?StyleAudit\.lean:(\d+):", original_location, diagnostic)
    else:
        diagnostic = re.sub(r"(?:\S*/)?Artifact\.lean:", lambda _: f"{source}:", diagnostic)
    if result.returncode:
        if not verbose and len(diagnostic) > 4000:
            diagnostic = diagnostic[:3200] + "\n... use --verbose for the full diagnostics ...\n" + diagnostic[-500:]
        raise ValueError(diagnostic.strip() or "Lean failed without diagnostics")
    if verbose and diagnostic:
        print(diagnostic, end="")
    return diagnostic


def audit(source, anchor, allowed, verbose, bundles):
    for digest in bundles:
        if not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid verifier bundle SHA-256: {digest}")
    lean = os.getenv("LEAN", "lean")
    version = subprocess.check_output([lean, "--githash"], text=True).strip()
    if version != LEAN_COMMIT:
        raise ValueError(f"Expected official Lean 4.36.0 commit {LEAN_COMMIT}, got {version}")
    library = linter_library(lean)
    original = source.read_bytes()
    with tempfile.TemporaryDirectory(prefix="ethpq-lint-") as tmp:
        cwd = Path(tmp)
        search = [str(Path(p).resolve()) for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(cwd), *search])}
        (cwd / "Artifact.lean").write_bytes(original)
        checked_lean([lean, "-DwarningAsError=true", "-R", cwd, "-o", "Artifact.olean",
                      "Artifact.lean"], cwd, env, source, verbose)
        report = cwd / "axioms.json"
        gate_env = {**env, "ETHPQ_AUDIT_ANCHOR": anchor or "", "ETHPQ_AUDIT_AXIOMS": ",".join(allowed),
                    "ETHPQ_AUDIT_REPORT": str(report)}
        checked_lean([lean, "-DwarningAsError=true", HERE / "AxiomAudit.lean"], cwd, gate_env,
                     source, verbose)
        result = json.loads(report.read_text())
        env["LEAN_PATH"] = os.pathsep.join((str(library), env["LEAN_PATH"]))
        insert = result.pop("header_end")
        styled = original[:insert] + STYLE_IMPORTS.encode() + original[insert:]
        footer = b"#lint+\n"
        gate_name = "Batteries #lint+ (including simpNF)"
        if bundles:
            env["ETHPQ_LINT_BUNDLES"] = ",".join(bundles)
            footer = (HERE / "BundleLint.lean.inc").read_bytes()
            gate_name = "Batteries defaults (including simpNF; bundle namespace excluded from defsWithUnderscore)"
        (cwd / "StyleAudit.lean").write_bytes(styled + b"\n" + footer)
        options = [f"-Dlinter.{name}=true" for name in STYLE]
        style = checked_lean([lean, "-DwarningAsError=true", *options, "StyleAudit.lean"],
                             cwd, env, source, verbose, insert_line=original.count(b"\n", 0, insert) + 1)
        if "-- All linting checks passed!" not in style or "simp-normal form" not in style:
            raise ValueError("Batteries #lint+ did not report a successful simpNF check")
        print(json.dumps({"status": "pass", "source": str(source.resolve()),
                          "sha256": hashlib.sha256(original).hexdigest(), "theorem": anchor,
                          **result, "bundle_namespaces": ["B_" + digest for digest in bundles],
                          "review_hints": hints(cwd / "Artifact.lean"), "gates": [*STYLE, gate_name,
                                              "warningAsError", "collectAxioms"]}))


def main():
    parser = argparse.ArgumentParser(prog="improver lint", description=__doc__)
    parser.add_argument("source", nargs="?", type=Path)
    parser.add_argument("--self-test", action="store_true", help="Run positive and negative controls")
    parser.add_argument("--verbose", action="store_true", help="Show successful Lean diagnostics as well")
    parser.add_argument("--theorem", help="Expected namespace-qualified theorem defined by the artifact")
    parser.add_argument("--bundle-sha256", action="append", default=[], metavar="DIGEST",
                        help="Verifier-supplied artifact digest whose generated B_DIGEST namespace is "
                             "excluded from definition naming checks (repeat for its dependencies)")
    parser.add_argument("--allow", nargs="*", default=DEFAULT_AXIOMS,
                        help="Exact policy list of allowed axiom names; pass --allow alone for none")
    args = parser.parse_args()
    try:
        if args.self_test:
            if args.source is not None:
                parser.error("--self-test takes no source")
            for suite in ("test.py", "test_review.py"):
                run([sys.executable, HERE / suite])
        elif args.source is None:
            parser.error("pass a Lean file or --self-test")
        else:
            audit(args.source, args.theorem, args.allow, args.verbose, args.bundle_sha256)
    except (OSError, ValueError, subprocess.CalledProcessError) as err:
        parser.exit(1, f"lint: {err}\n")


if __name__ == "__main__":
    main()
