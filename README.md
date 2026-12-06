# ImProver 2 for Lean 4.36.0

This fork optimizes one theorem or lemma in an existing Lean project. It builds the original file, extracts its proof and tactic goal states, and compares proposed rewrites against three ImProver 2 objectives. It writes the best verified result to a separate file for review. The original source wins on ties.

The port is based on the authors’ `optimized_eval_pipeline` revision `e392a546`, which includes the final experiments for *ImProver 2* and pins Lean 4.17.0. The corresponding upstream source and the paper describe the original experiments. [Research revision](https://github.com/riyazahuja/ImProver/tree/e392a546dc2b5af98df340604dc02e129d9f4ee5) · [Paper](https://arxiv.org/abs/2605.22885)

## Try it locally

Install Python 3.10+ and Lean 4.36.0 with Lake. A sparse checkout skips the historical training sets.

```sh
git clone --filter=blob:none --sparse https://github.com/playfaculty/ImProver.git
cd ImProver
git sparse-checkout set TrainingData ImProver436 scripts tests examples
lake build
./improver optimize --help
```

A small example uses a proof you can inspect directly.

```sh
work=$(mktemp -d)
cat > "$work/Example.lean" <<'LEAN'
namespace Example
theorem keep (p : Prop) (h : p) : p := by
  have saved : p := by exact h
  exact saved
end Example
LEAN
echo 'by exact h' > "$work/short.proof"
./improver optimize "$work/Example.lean" --theorem Example.keep \
  --candidate "$work/short.proof" --output "$work/Reviewed.lean"
diff -u "$work/Example.lean" "$work/Reviewed.lean"
```

For a project module, pass its source file and fully qualified public or private theorem name. The CLI uses the nearest Lake project, its import artifacts, module identity, plugins, dynamic libraries and Lean options. Supply `--project PATH` or `--module NAME` to override discovery. Standalone files use the Lean on your path.

## Generate and check a rewrite

A generator command receives the prompt on stdin. It can return a proof term or a single `<IMPROVED>…</IMPROVED>` declaration reproducing the original header. Prompts contain the preceding source, the selected declaration, and Lean’s goal state before each substantive tactic. Pass `--hint TEXT` to point to a relevant library lemma. Generation shares this context with the selected backend.

```sh
./improver optimize "$work/Example.lean" --theorem Example.keep --metric length \
  --generate "python3 scripts/proof_generator.py agy" --samples 2 \
  --output "$work/Generated.lean"
```

The Antigravity adapter requires an authenticated local `agy` installation. To run the authors’ length checkpoint on suitably provisioned hardware, serve a local copy with vLLM, then use the second command from the fork root. The optimizer does not install model weights. [Published checkpoint and revision](https://huggingface.co/riyazahuja/wSFT_length_iter_2/tree/4ea104cb1bd6205fd1f7169221e8b0e2bb0de9a0)

```sh
vllm serve /path/to/local/checkpoint --served-model-name riyazahuja/wSFT_length_iter_2
# In another shell:
./improver optimize "$work/Example.lean" --theorem Example.keep --metric length \
  --generate "python3 scripts/proof_generator.py serve" --output "$work/Generated.lean"
```

The server adapter defaults to the local OpenAI-compatible chat-completions URL and supports `--url`, `--model`, and an optional `IMPROVER_API_KEY`. Additional generation attempts receive the preceding proposal and a bounded compiler diagnostic or its checked score. Each attempt starts from the original theorem. Repeating `--candidate PATH` evaluates local terms alongside generated proposals. JSON output records every check, score, rejection, and selected proposal. If every proposal fails, the output contains the original file.

| Objective | Direction | What the score counts |
| --- | --- | --- |
| `length` | Minimize | Substantive elaborated tactic invocations using ImProver’s original `InfoTree.tactics_new` filter. A long proof term containing no tactics can score zero. |
| `dependency` | Minimize | Distinct explicitly written identifiers in the declaration that resolve to preceding theorems under ImProver’s namespace lookup. The statement contributes to this count. |
| `declarativity` | Maximize | Reachable spawned-child edges in the elaborated tactic goal tree, ImProver’s modularity measure. Ordinary subgoals contribute through their descendants. |

Review the diff for clarity. A metric win is a suggestion. The length score measures neither character count nor how easy a proof is to maintain. The checker requires the exact elaborated theorem type and universe parameters, accepts zero new transitive axioms, rejects `sorryAx`, and checks the rest of the file. It rewrites only the UTF-8 span of one ordinary `:=` proof. Ambiguous multi-declaration commands are rejected. Run project-specific linters and independent kernel checks where required. Lean elaboration runs tactics and metaprograms, so run untrusted inputs and generated code in an isolated environment.

## Validation and historical experiments

```sh
python3 -m unittest discover -s tests -v
```

For a standalone ethPQ source, run the policy and style checks together. The first run prepares the pinned Lean linter dependencies in a local cache. The report distinguishes required checks from advisory, line-specific suggestions.

```sh
./improver lint Candidate.lean --theorem Custody.result
```

The custody fixture compares a private helper in a complete published Ethereum proof, then checks the public result, axioms, definition closure, linters, and six kernels. [PeerDAS custody comparison](examples/custody/README.md)

The original training, retrieval and historical evaluation stack remains available at its exact 4.17 revision. A separate checkout keeps its toolchain and dependencies independent of this port.

```sh
git worktree add --detach ../ImProver-research e392a546dc2b5af98df340604dc02e129d9f4ee5
```

Use the original setup instructions and configuration for that checkout. [Upstream research README](https://github.com/riyazahuja/ImProver/blob/e392a546dc2b5af98df340604dc02e129d9f4ee5/README.md)
