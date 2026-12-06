#!/usr/bin/env python3
"""Calibrate the lint profile, dependency footprint and coverage assertions."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
NEGATIVE = {
    "multiGoal": ("theorem a : True ∧ True := by\n  constructor\n  trivial\n  trivial", "linter.style.multiGoal"),
    "show": ("theorem a : (fun x => x) 1 = 1 := by\n  show 1 = 1\n  rfl", "linter.style.show"),
    "setOption": ("set_option pp.all true\ntheorem a : True := .intro", "linter.style.setOption"),
    "heartbeat": ("set_option maxHeartbeats 300000 in\ntheorem a : True := .intro", "linter.style.maxHeartbeats"),
    "unscoped": ("set_option maxHeartbeats 300000\ntheorem a : True := .intro", "linter.style.setOption"),
    "auxLemma": ("def foo : Nat → Nat\n  | 0 => 0\n  | n + 1 => n\nexample := @foo.match_1", "linter.auxLemma"),
    "simpNF": ("def f : Nat := 0\ndef g : Nat := 0\ndef h : Nat := 0\n"
               "@[simp] theorem fg : f = g := rfl\n@[simp] theorem fh : f = h := rfl", "simpNF"),
    "empty": ("-- No declarations", "No declarations from Artifact"),
    "custom": ("axiom extra : False\ntheorem a : False := extra", "Unexpected axioms"),
    "private": ("private axiom unusedPrivate : False\ntheorem a : True := .intro", "Unexpected axioms"),
    "unfinished": ("import FixtureDependency\ntheorem a : False := viaSorry", "sorryAx"),
    "native": ("import FixtureDependency\ntheorem a : True := viaNative", "Unexpected axioms on a"),
}
GOOD = """-- 'sorry' and 'native_decide' in comments are harmless.
namespace Good
private theorem ok : True := .intro
theorem a : True ∧ True := by
  constructor
  · exact ok
  · show True
    trivial
end Good
"""


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        dependency = root / "FixtureDependency.lean"
        dependency.write_text("private theorem unfinished : False := by sorry\n"
                              "theorem viaSorry : False := unfinished\n"
                              "private theorem native : True := by native_decide\n"
                              "theorem viaNative : True := native\n")
        subprocess.run([os.getenv("LEAN", "lean"), "-o", "FixtureDependency.olean", dependency.name],
                       cwd=root, check=True, capture_output=True)
        source = root / "Control.lean"
        env = {**os.environ, "LEAN_PATH": str(root)}
        def check(name, text, marker=None, *args):
            source.write_text(text + "\n")
            p = subprocess.run([sys.executable, HERE / "run.py", source, *args], env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if marker is None:
                if p.returncode or json.loads(p.stdout)["status"] != "pass":
                    raise RuntimeError(f"{name} should have passed:\n{p.stdout}")
            elif p.returncode == 0 or marker not in p.stdout:
                raise RuntimeError(f"{name} should have failed with {marker!r}:\n{p.stdout}")
        for name, (text, message) in NEGATIVE.items():
            check(name, text, message)
        check("anchor", GOOD, "Missing expected theorem", "--theorem", "Good.missing")
        check("sorry cannot be allowed", NEGATIVE["unfinished"][0], "Unfinished proof on a: sorryAx",
              "--allow", "sorryAx")
        check("positive", GOOD, None, "--theorem", "Good.a", "--allow")
        check("private anchor", GOOD, None, "--theorem", "Good.ok")
        check("modern module", "/- license -/\nmodule\npublic theorem identity (p : Prop) (h : p) : p := h",
              None, "--theorem", "identity")
        check("justified override", "set_option maxHeartbeats 300000 in\n-- Reviewed resource budget.\n"
              "theorem a : True := .intro", None, "--theorem", "a")
        check("simpNF control", "/-- First marker. -/\ndef f : Nat := 0\n"
              "/-- Second marker. -/\ndef g : Nat := 1\n"
              "@[simp] theorem fg : f = 0 := rfl\n@[simp] theorem gh : g = 1 := rfl", None)
        first, second = "a" * 64, "b" * 64
        def wrapped(digest, decl_name="validName"):
            return (f"namespace B_{digest}\n/-- An example definition. -/\n"
                    f"def {decl_name} : Nat := 1\nend B_{digest}\n")
        flag = "--bundle-sha256"
        check("verified prefix", wrapped(first), None, flag, first)
        check("two verified bundles", wrapped(first) + wrapped(second), None, flag, first, flag, second)
        check("ordinary names", wrapped(first), "defsWithUnderscore")
        check("author suffix", wrapped(first, "bad_name"), "defsWithUnderscore", flag, first)
        check("similar namespace", wrapped(first) + wrapped(first[:-1]), "defsWithUnderscore", flag, first)
        check("unverified namespace", wrapped(first) + wrapped(second), "defsWithUnderscore", flag, first)
        check("incorrect digest", wrapped(first), "Missing verifier namespace", flag, second)
        check("invalid digest", wrapped(first), "Invalid verifier bundle SHA-256", flag, first[:-1])
        check("wrapped other lint", wrapped(first) + NEGATIVE["setOption"][0],
              "linter.style.setOption", flag, first)
        print(f"Passed {len(NEGATIVE) + 16} lint controls, including transitive native/sorry and private coverage.")


if __name__ == "__main__":
    main()
