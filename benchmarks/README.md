# Proof harness benchmarks

Run `bash benchmarks/fetch.sh` from the project root to download or verify the pinned upstream checkouts. The commit pins live in [`fetch.sh`](fetch.sh). The checkouts are ignored by the harness repository; keep them pristine and create separate workspaces for attempts. Fetching does not install Lean or download library caches. See the [smoke tests](../smoke-tests/README.md) for a first check of the shared toolchain and comparator.

| Suite | Upstream leaderboard | Local inputs |
| --- | --- | --- |
| PutnamBench (Lean 4) | [PutnamBench](https://trishullab.github.io/PutnamBench/leaderboard) | `putnambench/lean4/src/` |
| LeanEval | [Lean AI formalization leaderboard](https://lean-lang.org/eval/) | `lean-eval/generated/` and `lean-eval/manifests/` |

## Shared toolchain

The root [`lean-toolchain`](../lean-toolchain) is the harness pin for **both** suites. It matches the pinned LeanEval `latest` configuration and includes `lake comparator`. Use that configuration's Mathlib revision for both suites. The Pi runner should set `ELAN_TOOLCHAIN` from the root pin for solver and judge processes so workspace-local files cannot select a different Lean version. The upstream checkouts are inputs, not the harness's execution environments.

## PutnamBench

Use the Lean 4 split (672 problems), not the Isabelle or Rocq splits. Keep the two leaderboard tracks separate:

- **With answer:** use upstream's `lean4/scripts/rewrite_solutions.py` in a staging copy to inline the provided answers.
- **No answer:** raw Lean files can include the answers in comments. Build answer-free inputs and expose only those inputs to the solver, not the raw checkout. For problems with answer placeholders, report how the inferred answers were reviewed for faithfulness to the original problem.

PutnamBench's source snapshot was authored against Lean `v4.33.1`. Before scoring, stage its problems under the shared Lean and Mathlib pins, validate that the statements still elaborate, and record any compatibility edits. Use comparator to check the target statement and reject proofs that rely on `sorry` or unapproved axioms. Report results as a port of the pinned PutnamBench snapshot, not as an exact reproduction of upstream-toolchain runs.

## LeanEval

`run --benchmark lean-eval` selects `manifests/sets/v1.toml` (128 problems at this pin); `--problem ID` selects any generated catalog workspace, including tasks outside v1. The adapter reads the original targets and axiom policy from `config.json`, including multiple theorems and definition targets. Solvers edit `Submission.lean` and may use `Submission/`. The judge builds the original `Challenge.lean` and `Solution.lean` in separate sandboxes, using its own copy of `ChallengeDeps.lean` when present. The harness runs both Lean and NanoDa.

Problems that import extra packages (for example TauCeti) require those packages and their compiled caches. Prepare them for the root Lean/Mathlib pins, then pass `--packages-dir PATH` to the directory containing Mathlib and the other packages, each with `.lake/build/lib/lean` and its source checkout. The solver and judge are networkless; they do not fetch missing packages.

## Custom Lean benchmarks

Pass `--benchmark path/to/benchmark.json` to use a local benchmark with no code change. A manifest names the suite, its revision, and a directory of workspaces relative to the manifest:

```json
{"benchmark":"my-suite","revision":"my-pinned-revision","workspace_dir":"problems"}
```

Each `problems/<id>/` contains `Challenge.lean`, a starter `Submission.lean`, and `config.json` listing `theorem_names` and/or `definition_names`, and optionally `permitted_axioms`. Include `Solution.lean` if the judge needs a trusted wrapper around submission declarations; otherwise the judge checks `Submission` directly. Put shared trusted definitions in `ChallengeDeps.lean` or `Support/`, and starter helpers in `Submission/`. The runner ignores workspace build scripts and builds the local Lean module graph in Docker. An optional `problems` array in the manifest sets the order for bulk runs; `--problem ID` selects by workspace directory regardless of that array.

## Pi runs

Pi should run each model attempt in an isolated workspace. Run the judge outside the model's control; don't give the solver unrestricted file or shell access to the host, the judge, or hidden benchmark inputs. For comparable runs, record the benchmark commit, problem IDs and statement revisions where available, track or set, dependency configuration, model, budget, and tool access (including whether TheoremSearch is enabled).
