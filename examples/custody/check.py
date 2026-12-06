"""Compare a one-proof edit to the published, pinned PeerDAS custody bundle."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
COMMIT = "72161c2084f628ab5e087950253b9653f5e5ed79"
BUNDLE_URL = (f"https://raw.githubusercontent.com/MuncleUscles/verified-ethereum/{COMMIT}/"
              "research/artifacts/custody-warm-cache.json")
BUNDLE_HASH = "356020161eb447fe7f5e6c823daa588802a54fd7a44842afb657bddca4dab311"
PROTOCOL_REV = "a2a28236abd2f4f91cd637333a4c75b36e625b31"


def run(args, directory, env, output=None):
    if output:
        with output.open("wb") as dest:
            subprocess.run(args, cwd=directory, env=env, stdout=dest, check=True, timeout=240)
    else:
        subprocess.run(args, cwd=directory, env=env, stdout=sys.stderr, check=True, timeout=240)


def audit_bundle(raw, directory, protocol, env):
    from full_lean.bundle import ALLOWED_AXIOMS, assemble, load_closure, theorem
    from full_lean.export import Export, audit, qualified, semantics
    from verify_full_lean import PRIMITIVES

    directory.mkdir()
    root, _, _ = load_closure(raw, json.dumps({"version": 1, "artifacts": []}, indent=2).encode())
    source, imports = assemble([root])
    (directory / "Candidate.lean").write_bytes(source)
    env = dict(env, LEAN_PATH=str(directory))
    run(["lean", "--trust=0", "-DwarningAsError=true", "-o", "Candidate.olean", "Candidate.lean"],
        directory, env)
    proof = directory / "candidate.ndjson"
    target = theorem(root)
    run(["leanexport", "Candidate", "--", target, *PRIMITIVES, *ALLOWED_AXIOMS],
        directory, env, proof)
    plan = {"imports": imports, "exports": [str(proof)]}
    (directory / "baseline-plan.json").write_text(json.dumps(plan))
    baseline = directory / "baseline.ndjson"
    run(["lean", "--run", protocol / "lean/full_lean/ExportBaseline.lean", "baseline-plan.json"],
        directory, env, baseline)
    trusted_env, candidate_env = Export.read(baseline), Export.read(proof)
    for name in [*PRIMITIVES, *ALLOWED_AXIOMS]:
        if any(qualified(name) not in export.constants for export in [trusted_env, candidate_env]):
            raise ValueError(f"missing trusted primitive or axiom in export: {name}")
    trusted, _, axioms = audit(candidate_env, trusted_env, target, ALLOWED_AXIOMS, [])
    statement, statement_hash, definitions_hash, _ = semantics(candidate_env, target, trusted)
    config = {"use_stdin": False, "export_file_path": str(proof), "permitted_axioms": ALLOWED_AXIOMS,
              "unpermitted_axiom_hard_error": True, "num_threads": 2, "nat_extension": True,
              "string_extension": True}
    (directory / "nanoda.json").write_text(json.dumps(config))
    kernels = [["leanchecker", "--silent", "--from-export", proof],
               ["leanchecker-paranoid", "--silent", "--from-export", proof],
               ["lean4lean", "--import", proof], ["nanoda_bin", "nanoda.json"],
               ["con-leche", proof], ["con-ron", proof]]
    for command in kernels:
        run(command, directory, env)
    lint = json.loads(subprocess.check_output(
        [sys.executable, HERE / "lint/run.py", directory / "Candidate.lean", "--theorem", target,
         "--bundle-sha256", root["bundle_hash"], "--allow", *ALLOWED_AXIOMS],
        cwd=directory, env=env, timeout=240))
    if lint["sha256"] != hashlib.sha256(source).hexdigest():
        raise ValueError("lint inspected different bytes from the kernel export")
    return {"statementHash": statement_hash, "definitionClosureHash": definitions_hash,
            "statementBytes": len(statement.encode()), "axioms": sorted(axioms),
            "exportBytes": proof.stat().st_size, "kernelsPassed": [cmd[0] for cmd in kernels],
            "lint": {"sha256": lint["sha256"], "declarations": lint["declarations"],
                     "reviewHints": lint["review_hints"]}}


def verify(args):
    if args.bundle:
        original = args.bundle.read_bytes()
    else:
        with urlopen(BUNDLE_URL, timeout=30) as response:
            original = response.read(32769)
    if hashlib.sha256(original).hexdigest() != BUNDLE_HASH:
        raise ValueError("baseline hash differs from the published custody artifact")
    protocol = args.protocol.resolve()
    rev = subprocess.check_output(["git", "-C", protocol, "rev-parse", "HEAD"], text=True).strip()
    if rev != PROTOCOL_REV:
        raise ValueError(f"expected the track's verifier at {PROTOCOL_REV}, got {rev}")
    sys.path[:0] = [str(protocol / "scripts"), str(protocol / "lean")]
    env = dict(os.environ)
    if args.lean_bin:
        env["PATH"] = str(args.lean_bin.resolve()) + os.pathsep + env["PATH"]
        env["LEAN"] = str(args.lean_bin.resolve() / "lean")
    version = subprocess.check_output(["lean", "--version"], env=env, text=True)
    if "version 4.36.0," not in version:
        raise ValueError(f"expected Lean 4.36.0, got {version.strip()}")
    baseline = json.loads(original)
    if baseline["theorem"] != "Custody.result" or baseline["dependencies"] != []:
        raise ValueError("unexpected entry point or dependency manifest")
    with tempfile.TemporaryDirectory(prefix="custody-comparison-") as temp:
        tmp = Path(temp)
        source = baseline["source"]
        before, after = tmp / "Original.lean", tmp / "Optimized.lean"
        before.write_text(source, encoding="utf-8")
        left = source.index(" := by", source.index("private theorem sum_const")) + len(" := ")
        right = source.index("\n\nprivate theorem mass", left)
        controls = [("tie", source[left:right]), ("invalid", "by exact rfl"),
                    ("new-axiom", "by simp [total, List.map_const', List.sum_replicate_nat]")]
        cli = [sys.executable, str(REPO / "scripts/optimize_lean.py"), str(before),
               "--theorem", "Custody.sum_const", "--metric", "length", "--output", str(after)]
        for label, proof in controls:
            file = tmp / (label + ".proof")
            file.write_text(proof, encoding="utf-8")
            cli.extend(["--candidate", str(file)])
        if args.generate:
            cli.extend(["--generate", args.generate, "--hint",
                        "Preserve both readable induction cases and the original propext-only footprint. "
                        "Can simplification using the induction hypothesis discharge the successor case "
                        "without arithmetic automation? Avoid lemmas introducing Quot.sound."])
        else:
            cli.extend(["--candidate", str(HERE / "constant-sum.proof")])
        result = subprocess.run(cli, cwd=REPO, env=env, text=True, stdout=subprocess.PIPE,
                                check=True, timeout=240)
        scores = json.loads(result.stdout)
        tie, invalid, extra, winner = scores["candidates"]
        if (tie.get("scores") != scores["baseline_scores"] or invalid["status"] != "rejected"
                or extra["status"] != "rejected" or "Quot.sound" not in extra["reason"]):
            raise ValueError(f"the control cases failed: {scores['candidates'][:3]}")
        if not scores["improved"] or winner["status"] != "checked":
            raise ValueError(f"no strictly improving checked candidate: {winner}")
        candidate = after.read_text(encoding="utf-8")
        if before.read_text(encoding="utf-8") != source:
            raise ValueError("optimizer modified its input")
        prefix, suffix = source[:left], source[right:]
        if not candidate.startswith(prefix) or not candidate.endswith(suffix):
            raise ValueError("the optimizer modified text outside the selected proof")
        old_size = len(source[left:right].encode())
        proof_term = candidate[left:-len(suffix)]
        new_size = len(proof_term.encode())
        if not 0 < new_size < old_size:
            raise ValueError(f"expected a strictly smaller proof, got {old_size} to {new_size} bytes")
        revised = dict(baseline, source=candidate)
        raw = (json.dumps(revised, ensure_ascii=False, indent=2) + "\n").encode()
        first = audit_bundle(original, tmp / "before", protocol, env)
        second = audit_bundle(raw, tmp / "after", protocol, env)
        for field in ["statementHash", "definitionClosureHash", "axioms", "statementBytes"]:
            if first[field] != second[field]:
                raise ValueError(f"optimization changed {field}")
        report = {"sourceCommit": COMMIT, "baselineBundleHash": BUNDLE_HASH,
                  "selectedProof": "Custody.sum_const", "publicTheorem": "Custody.result",
                  "proofTerm": proof_term, "optimizedSourceSha256": hashlib.sha256(candidate.encode()).hexdigest(),
                  "proofBytes": {"before": old_size, "after": new_size},
                  "scores": {"before": scores["baseline_scores"], "after": winner["scores"]},
                  "controls": {"tie": tie["status"], "invalid": invalid["status"],
                               "extraAxiom": extra["reason"]},
                  "before": first, "after": second}
        print(json.dumps(report, indent=2))
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, help="offline copy of the pinned JSON bundle")
    parser.add_argument("--protocol", type=Path, required=True, help="track-pinned pnp.fun checkout")
    parser.add_argument("--lean-bin", type=Path, help="Lean 4.36.0 and the six verifier executables")
    parser.add_argument("--generate", help="proof generator command; defaults to the reviewed term")
    args = parser.parse_args()
    try:
        verify(args)
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"comparison failed: {exc}\n")


if __name__ == "__main__":
    main()
