# Standalone Lean artifact lint

From the fork root, calibrate the install once and lint the materialized source used by the target verifier, including its imports and prerequisite declarations.

```sh
./improver lint --self-test
./improver lint Candidate.lean --theorem Custody.result
```

One JSON line gives the file's SHA-256, theorem, declaration count, transitive axioms, enabled checks and up to eight advisory findings with original source locations. A failed check exits nonzero with bounded diagnostics. Use `--verbose` for full output.

When the verifier has assembled the source under generated `B_<digest>` namespaces, repeat `--bundle-sha256 DIGEST` for each hash supplied by its verified dependency closure. The naming check then evaluates the authored suffix using Mathlib’s pinned `isBadNameWithUnderscore` predicate. Every other namespace and check keeps the standard behavior. The receipt lists the supplied namespaces. An absent namespace fails the run.

- Lean compiles the original bytes with warnings as errors. The axiom audit covers all artifact-owned declarations, including private and generated ones, and requires nonzero coverage and the supplied theorem. The default allowlist is `propext Classical.choice Quot.sound`. Supply the track's list with `--allow AXIOM ...`, or `--allow` for none. A dependency on `sorryAx` always fails.
- A scratch copy runs the five self-contained Mathlib checks (`auxLemma`, `style.maxHeartbeats`, `style.multiGoal`, `style.setOption`, `style.show`) and all ten Batteries default checks with `#lint+`, including `simpNF`. Parsed-source hints flag specific sites for review. Proof structure, canonical API design and whether a heartbeat override is necessary still need judgment or measurement. The calibration exercises positive and negative controls. [Trail of Bits’ linter profiles](https://github.com/trailofbits/skills/blob/149d7b21f4067765b82e67029730b42d228ef4b4/plugins/writing-lean-proofs/skills/writing-lean-proofs/references/linting.md)

## Installation and pins

Use Python 3.10+, curl and the official Lean 4.36.0 compiler on Linux or macOS. `LEAN` selects the binary. `LEAN_PATH` supplies the target project's compiled dependencies when needed. The first run fetches 17 files at the immutable Mathlib, Batteries and ImportGraph revisions listed in [run.py](run.py), validates [their SHA-256 hashes](modules.sha256) and builds them in `~/.cache/ethpq-lint436`. Later runs use the cache offline. Set `ETHPQ_LINT_CACHE` to change its location.
