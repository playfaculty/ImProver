"""Select a verified proof rewrite in an existing Lean 4.36.0 project."""

import argparse
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from proof_generator import generate

ROOT = Path(__file__).resolve().parent.parent
METRICS = {
    "length": ("minimize", "the number of substantive tactics in the elaborated proof"),
    "dependency": ("minimize", "the number of distinct theorem dependencies explicitly named in the declaration"),
    "declarativity": ("maximize", "the count of spawned-child edges in the tactic goal tree"),
}


def run(args, cwd, timeout, env=None):
    process = subprocess.run(args, cwd=cwd, env=env, timeout=timeout,
                             capture_output=True, text=True)
    if process.returncode:
        raise ValueError((process.stderr + process.stdout).strip() or f"Command failed: {args[0]}")
    return process.stdout.strip()


def project_for(source):
    for directory in source.parents:
        if any((directory / name).is_file() for name in ("lakefile.lean", "lakefile.toml")):
            return directory
    return None


class Inspector:
    def __init__(self, source, project, module, theorem, timeout):
        self.source = source
        self.cwd = project or source.parent
        self.theorem = theorem
        self.timeout = timeout
        if not shutil.which("lake"):
            raise ValueError("Install Lake and leanprover/lean4:v4.36.0, then rerun this command.")
        run(["lake", "build", "ImProver436"], ROOT, timeout)
        prefix = ["lake", "env"] if project else []
        sysroot = run([*prefix, "lean", "--print-prefix"], self.cwd, timeout)
        self.lean = str(Path(sysroot) / "bin" / "lean")
        version = run([self.lean, "--version"], self.cwd, timeout)
        if "version 4.36.0," not in version and "version 4.36.0 (" not in version:
            raise ValueError(f"Target project requires Lean 4.36.0 for this port; found {version}")
        env = os.environ.copy()
        self.setup = None
        if project:
            self.setup = json.loads(run(["lake", "setup-file", str(source)], self.cwd, timeout))
            keys = ["LEAN_PATH", "LEAN_SRC_PATH", "PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"]
            get_env = "import os,json; print(json.dumps({k:os.environ[k] for k in " + repr(keys) + " if k in os.environ}))"
            env.update(json.loads(run([*prefix, sys.executable, "-c", get_env], self.cwd, timeout)))
        self.module = module or (self.setup["name"] if self.setup else f"«{source.stem}»")
        search = env.get("LEAN_PATH", "")
        paths = [str(ROOT / ".lake/build/lib/lean"), *(p for p in search.split(os.pathsep) if p)]
        env["LEAN_PATH"] = os.pathsep.join(paths)
        self.env = env

    def evaluate(self, input_path, directory, span=None):
        report = directory / "report.json"
        report.unlink(missing_ok=True)
        setup_path = "-"
        if self.setup:
            setup_path = str(directory / "module-setup.json")
            Path(setup_path).write_text(json.dumps(self.setup), encoding="utf-8")
        args = [self.lean, "--run", str(ROOT / "ImProver436.lean"), str(input_path),
                str(self.source), setup_path, self.module, self.theorem, str(report)]
        if span:
            args.extend(str(index) for index in span)
        run(args, self.cwd, self.timeout, self.env)
        return json.loads(report.read_text(encoding="utf-8"))


def prompt_for(metric, hint, theorem, source, baseline):
    first = baseline["proof_start"]
    last = baseline["proof_end"]
    start = baseline["decl_start"]
    # Provide surrounding declarations once, then mark exactly the training example's target.
    context = source[:start].decode()
    code = source[start:last].decode()
    direction, explanation = METRICS[metric]
    states = []
    for goal in sorted(baseline["goals"], key=lambda g: g["byte"]):
        line = source[first:goal["byte"]].count(b"\n") + 1
        states.append(f"Proof line {line} before tactic:\n{goal['before']}")
    return (f"Rewrite the proof of {theorem} in Lean 4.36.0. {direction.capitalize()} {explanation}. "
            f"The current score is {baseline['scores'][metric]}. Keep the proof readable, preserving "
            "the statement, imports and axioms. Return a complete proof term after :=. "
            "If returning an <IMPROVED> declaration, reproduce the declaration header exactly.\n"
            + (f"Additional context: {hint}\n" if hint else "")
            + f"<FILE_CONTEXT>\n{context}\n</FILE_CONTEXT>\n"
            + "<GOAL_STATE>\n" + "\n".join(states) + "\n</GOAL_STATE>\n"
            + f"<CURRENT>\n{code}\n</CURRENT>\n")


def proposal_term(raw, source, baseline):
    """Extract a tagged model answer only when its header is a copy of the original."""
    answer = raw.strip().encode("utf-8")
    opening, closing = b"<IMPROVED>", b"</IMPROVED>"
    if answer.startswith(opening) and answer.endswith(closing):
        declaration = answer[len(opening):-len(closing)].strip()
        header = source[baseline["decl_start"]:baseline["proof_start"]].rstrip()
        if declaration.startswith(header):
            return declaration[len(header):].strip()
        raise ValueError("Tagged declaration changed the original theorem header.")
    return answer


def write_output(path, content):
    # A failed run must leave both the input source and an existing output intact.
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as dest:
        temp = Path(dest.name)
        try:
            dest.write(content)
            dest.flush()
            if path.exists():
                temp.chmod(path.stat().st_mode & 0o777)
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp, path)
    finally:
        temp.unlink(missing_ok=True)


def optimize(args):
    source_path = args.input.resolve(strict=True)
    output = args.output.resolve()
    if source_path == output:
        raise ValueError("Choose a separate --output file for review.")
    source = source_path.read_bytes()
    project = args.project.resolve(strict=True) if args.project else project_for(source_path)
    inspector = Inspector(source_path, project, args.module, args.theorem, args.timeout)
    with tempfile.TemporaryDirectory(prefix="improver-") as temporary:
        tmp = Path(temporary)
        snapshot = tmp / "baseline.lean"
        snapshot.write_bytes(source)
        baseline = inspector.evaluate(snapshot, tmp)
        if "sorryAx" in baseline["axioms"]:
            raise ValueError("The selected baseline theorem depends on sorryAx.")
        lo, hi = baseline["proof_start"], baseline["proof_end"]
        metric = args.metric
        initial = baseline["scores"][metric]
        best_score, best_source, selected = initial, source, None
        results = []
        prompt = prompt_for(metric, args.hint, args.theorem, source, baseline)
        proposals = [(str(path), path) for path in args.candidate]
        if args.generate:
            proposals += [(f"generation {i + 1}", None) for i in range(args.samples)]
        feedback = ""
        for label, path in proposals:
            raw = None
            result = {"candidate": label}
            results.append(result)
            try:
                raw = path.read_text(encoding="utf-8") if path else generate(args.generate, prompt + feedback, args.timeout)
                term = proposal_term(raw, source, baseline)
                if not term:
                    raise ValueError("Empty proof term")
                replacement = source[:lo] + term + source[hi:]
                trial = tmp / "candidate.lean"
                trial.write_bytes(replacement)
                checked = inspector.evaluate(trial, tmp, (lo, lo + len(term)))
                if checked["type"] != baseline["type"] or checked["universes"] != baseline["universes"]:
                    raise ValueError("Replacement changed the elaborated theorem type.")
                new_axioms = set(checked["axioms"]) - set(baseline["axioms"])
                if new_axioms:
                    raise ValueError("Replacement introduced axioms: " + ", ".join(sorted(new_axioms)))
                scores = checked["scores"]
                score = scores[metric]
                result.update(status="checked", scores=scores, axioms=checked["axioms"])
                improves = score > best_score if metric == "declarativity" else score < best_score
                if improves:
                    best_score, best_source, selected = score, replacement, label
                if path is None:
                    feedback = (f"\nPrevious checked proposal scored {score}; the best score is "
                                f"{best_score}. Try a different proof if you can improve it.\n"
                                f"<PREVIOUS>\n{raw[:3000]}\n</PREVIOUS>\n")
            except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
                result.update(status="rejected", reason=str(exc))
                if path is None and raw is not None:
                    feedback = ("\nRepair the previous proposal using this check result.\n"
                                f"<PREVIOUS>\n{raw[:3000]}\n</PREVIOUS>\n"
                                f"<DIAGNOSTIC>\n{str(exc)[:3000]}\n</DIAGNOSTIC>\n")
        if source_path.read_bytes() != source:
            raise ValueError("Source changed during optimization. Rerun on the current file.")
        write_output(output, best_source)
        return {"theorem": args.theorem, "metric": metric, "baseline": initial, "selected": best_score,
                "improved": selected is not None, "selected_candidate": selected,
                "baseline_scores": baseline["scores"], "baseline_axioms": baseline["axioms"],
                "candidates": results, "output": str(output)}


def main():
    parser = argparse.ArgumentParser(prog="improver optimize", description=__doc__)
    parser.add_argument("input", type=Path, metavar="INPUT.lean")
    parser.add_argument("--theorem", required=True, help="Namespace-qualified declaration, including private theorems")
    parser.add_argument("--metric", choices=METRICS, default="length")
    parser.add_argument("--output", required=True, type=Path, help="Separate Lean file containing the selected proof")
    parser.add_argument("--candidate", action="append", default=[], type=Path,
                        help="File containing one replacement proof term, repeatable")
    parser.add_argument("--generate", metavar="COMMAND", help="Read a prompt on stdin, write one proof term on stdout")
    parser.add_argument("--samples", type=int, default=1, help="Generation attempts, with feedback from the preceding check")
    parser.add_argument("--hint", default="", help="Optional local lemmas or guidance to include in generation")
    parser.add_argument("--project", type=Path, help="Lake project root (default: nearest ancestor with a Lakefile)")
    parser.add_argument("--module", help="Lean module name, for example for a project with a custom source root")
    parser.add_argument("--timeout", type=float, default=180, help="Timeout per build, check, or generation, in seconds")
    args = parser.parse_args()
    if not (args.candidate or args.generate) or args.samples < 1 or not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("Provide --candidate or --generate, a positive sample count and a positive timeout.")
    try:
        print(json.dumps(optimize(args), ensure_ascii=False, indent=2))
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as exc:
        parser.exit(1, f"improver: {exc}\n")


if __name__ == "__main__":
    main()
