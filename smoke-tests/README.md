# Proof checker smoke tests

From the project root (Python 3.11+, Elan, and working bubblewrap 0.12.0+):

```sh
bash benchmarks/fetch.sh
python3 smoke-tests/run.py --prepare  # first run: fetch the relevant Mathlib cache
python3 smoke-tests/run.py            # reuse the installed dependencies
```

The tests use the root Lean pin and the same Mathlib revision as LeanEval. They take the statements of **LeanEval `two_plus_two`** and **PutnamBench `putnam_1988_b1`** from the pinned snapshots, preserving the statements but replacing the broad `import Mathlib` with a smaller import. The upstream checkouts are not edited.

`lake comparator` must accept both fixed proofs in Lean and NanoDa, reject a `sorry` proof at its axiom check, and reject a changed statement at its comparison step. A failed build or crashed judge does not count as a successful rejection. Exclude these known fixtures from model scores.

If bubblewrap is missing or blocked, the default command fails rather than skipping sandboxing. See [LeanEval's bubblewrap setup](../benchmarks/lean-eval/README.md#5-run-comparator-locally) or set `COMPARATOR_BWRAP` to a working installation. To check **only the fixed, trusted fixtures** without testing sandboxing, run:

```sh
python3 smoke-tests/run.py --prepare --trusted-fixtures-only
```

Never use the trusted-fixture mode for model output. These tests don't run a Pi agent or certify the production sandbox; they exercise the benchmark inputs, shared toolchain, and proof judge.
