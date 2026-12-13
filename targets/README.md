# Proving targets

Open problems for the harness to attack. You drive the work from Pi with `/task` and the project skills in [`skills/`](../skills), which are linked in as `.pi/skills`. `judge.sh` gives the verdict: it runs the same checks as the benchmark runner (networkless Docker sandbox, `leanexport`, `lake comparator`, Lean and NanoDa kernels) as a shell command that a `/task` oracle can call.

| Skill | Job | Typical driver |
|---|---|---|
| `ott-survey` | Find problems and check whether they're still open; maintains `open-type-theory/CATALOGUE.md` | `/task --goal` |
| `ott-formalize` | Turn a catalogue entry into trusted definitions and target workspaces | `/task --goal` |
| `ott-prove` | Attack a target until the judge accepts | `/task --verify` |

## Attack a target

From the project root in Pi:

```sh
bash targets/judge.sh --pin targets/open-type-theory/bomega_fpc_exists targets/open-type-theory/bomega_fpc_not_exists
```

That prints the digest of the trusted inputs and a ready-to-paste line:

```text
/task --verify "bash targets/judge.sh --any --expect <digest> targets/open-type-theory/bomega_fpc_exists targets/open-type-theory/bomega_fpc_not_exists" Follow skills/ott-prove/SKILL.md on targets/open-type-theory/bomega_fpc_exists targets/open-type-theory/bomega_fpc_not_exists
```

`--any` passes when either direction is proved. `--expect` makes verification fail if anyone edits `Challenge.lean`, `config.json` or `Support/`. Document each accepted proof in its workspace's `README.md`, alongside `Submission.lean` and `Submission/`. Keep supporting research under that workspace's `notes/`. See the [proper storage](open-type-theory/tronci_storage_implies_adequacy/README.md) and [Krivine storage](open-type-theory/tronci_krivine_storage_implies_adequacy/README.md) examples.

For an opt-in parallel proving run, append `Use the ott-prove subagent playbook with up to four DeepSeek children.` to the generated `/task` line. The [playbook](../skills/ott-prove/references/fanout.md) pins the child model and splits the first wave into literature, witness search, invariant testing, and a Lean calibration lemma. It does not change the verifier.

## Formalize or survey

```text
/task --goal Follow skills/ott-formalize/SKILL.md to formalize catalogue entry #3 (F_ω typability collapse)
/task --goal Follow skills/ott-survey/SKILL.md to check the status of every entry marked unverified
```

## Scripts

- **`judge.sh WS...`** judges each workspace's `Submission.lean` plus its `Submission/` helpers. It exits 0 when all are accepted (with `--any`, when one is), 1 when rejected, and 2 on an error or digest mismatch. Logs go to `WS/.judge/`. Two other modes:
  - `--check` validates new targets: the Challenge must export, and its `sorry` starter must be rejected.
  - `--pin` prints the digest and the `/task` line.
- **`lean.sh WS [FILE]`** is a fast local compile, without Docker, against the pinned toolchain and Mathlib. It builds the workspace's imports first.

Both need the runner's prepared Mathlib cache and Docker image (`python3 runner/run.py prepare`), plus `jq`.

## Layout

```
open-type-theory.json            manifest (keeps the targets runnable by runner/run.py too)
open-type-theory/
  CATALOGUE.md                   problems, sources, status with evidence
  <id>/README.md                 theorem, proof guide, scope and verification
  <id>/notes/                    optional supporting research and experiments
  shared/Support/BOmega.lean     trusted definitions and proved sanity lemmas
  bomega_no_reducing_fpc/        known result (Statman 1993), calibration
  bomega_fpc_exists/             OPEN, positive direction
  bomega_fpc_not_exists/         OPEN, negative direction
```

Each workspace has `Challenge.lean`, `Submission.lean` and `config.json`, plus `Support/` symlinks into `shared/`, so both directions always use the same definitions.
