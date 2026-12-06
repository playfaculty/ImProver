# PeerDAS custody proof comparison

The fixture is the exact [merged custody bundle](https://github.com/MuncleUscles/verified-ethereum/blob/72161c2084f628ab5e087950253b9653f5e5ed79/research/artifacts/custody-warm-cache.json) from verified-ethereum #161. The comparison changes only the body of the private `Custody.sum_const` lemma. Its original proof uses induction and arithmetic automation. The replacement retains both induction cases and uses the induction hypothesis to discharge the successor case by simplification. A seemingly shorter standard-library shortcut imports an additional axiom into this helper.

Use the [track-pinned verification tools](https://github.com/MuncleUscles/pnp.fun/tree/a2a28236abd2f4f91cd637333a4c75b36e625b31), the track's Lean 4.36.0 compiler and six kernel binaries, and the [pinned Mathlib/Batteries lint profile](lint/README.md). In the fork root, run:

```sh
python3 examples/custody/check.py \
  --protocol "$OPEN_MATH_VERIFIER_DIR" \
  --lean-bin "$LEAN_BIN"
```

The linter builds its pinned module cache on first use. Supply `--bundle PATH` to use a local copy of the pinned JSON. Otherwise the comparison fetches only that bundle and verifies its SHA-256. It rebuilds both versions in a temporary directory, runs all six kernels and the Lean linters, and prints the proof size, public statement hash, definition-closure hash, allowed axioms and export size. The default candidate is the reviewed proof in this directory. The published declaration, submission record, attribution and dependencies are preserved.

To request a fresh candidate for trusted local evaluation, pass a generator command:

```sh
--generate "python3 scripts/proof_generator.py agy"
```

The Antigravity adapter uses the authenticated local CLI and expects its structured JSON proof response. For an existing vLLM chat-completions server, substitute:

```sh
--generate "python3 scripts/proof_generator.py serve --url http://127.0.0.1:8000/v1/chat/completions"
```

The default served-model name is [riyazahuja/wSFT_length_iter_2](https://huggingface.co/riyazahuja/wSFT_length_iter_2/tree/4ea104cb1bd6205fd1f7169221e8b0e2bb0de9a0). With an already-provisioned checkpoint, the server command is `vllm serve /path/to/local/checkpoint --served-model-name riyazahuja/wSFT_length_iter_2`. The adapter sends one request to the configured server. Set `IMPROVER_API_KEY` if the server needs a bearer token. It never requests checkpoint downloads.
