#!/usr/bin/env python3
"""Check source locations, quoted syntax, distinct rules, and bounded output."""

from pathlib import Path
import tempfile

from review import hints


FIXTURE = """import Lean

open Lean

-- trace_state
/-- A tactic quotation. -/
def syntaxExample : MacroM (TSyntax `tactic) := `(tactic| trace_state)
def words := "exact? rw? trace_state"
theorem marker : True := by
  let _ := "trace_state"
  -- trace_state
  trace_state
  trace_state
  trivial

theorem searchOnce : True := by
  exact?
theorem searchTwice : True := by
  apply?
theorem byRewrite (x : Nat) : 0 + x = x := by
  rw?
theorem byGrind (p : Prop) (h : p) : p := by
  grind?

def wrap (p : Prop) := p
theorem transparency (p : Prop) (h : p) : wrap p ∧ wrap p := by
  constructor
  · unfold wrap
    exact h
  · unfold wrap
    exact h
theorem equality (x y : Nat) (h : x = y) : x + x = y + y := by
  erw [h]

theorem quotedTactic : True := by
  let _ : MacroM (TSyntax `tactic) := `(tactic| trace_state)
  trivial
"""


def main():
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Review.lean"
        path.write_text(FIXTURE)
        result = hints(path)
        actual = [(x["kind"], x["line"], x["column"]) for x in result]
        expected = [("trace-state", 12, 3), ("search-suggestion", 17, 3),
                    ("search-suggestion", 19, 3), ("search-suggestion", 21, 3),
                    ("search-suggestion", 23, 3), ("repeated-unfold", 30, 5), ("erw", 33, 3)]
        if actual != expected:
            raise ValueError(f"Unexpected source diagnostics: {actual!r}")
        if "Replay `exact " not in result[1]["message"]:
            raise ValueError("Expected Lean's inferred replacement for exact?")
        path.write_text(FIXTURE + "\n" + 10 * "example : True := by trace_state; trivial\n")
        bounded = hints(path)
        if len(bounded) != 8 or bounded[-1]["line"] != 39:
            raise ValueError(f"Expected eight source-ordered suggestions: {bounded!r}")
        path.write_text("example : True := by first | trivial | exact?\n")
        if hints(path):
            raise ValueError("Unexpected suggestion for an unexecuted search tactic")
        print("Proof review controls passed.")


if __name__ == "__main__":
    main()
