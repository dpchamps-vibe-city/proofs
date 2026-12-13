---
name: ott-prove
description: Attack an open-type-theory proving target under targets/, either an open problem with one workspace per direction or a known result used for calibration, until targets/judge.sh accepts a proof. Use when asked to prove or refute a target under targets/, including from a /task oracle loop that verifies with targets/judge.sh.
---

# Prove an open-type-theory target

Some targets are open problems: nobody knows the answer, and a proof would be new mathematics. Work like a researcher. Run experiments, form conjectures, prove lemmas and keep a written record. A /task loop repeats the same prompt until the judge accepts, so every round must leave the next one better placed.

## The workspace

Each target is a directory `targets/<family>/<id>/`:

| File | Role | Edit? |
|---|---|---|
| `Challenge.lean` | The fixed statement, ending in `sorry` | never |
| `config.json` | Target names and permitted axioms | never |
| `Support/*.lean` | Trusted definitions and proved lemmas (symlinks into `<family>/shared/Support/`) | never |
| `Submission.lean` | Your proof of exactly the Challenge statement | yes |
| `Submission/**/*.lean` | Your helper modules, imported as `Submission.<Name>` | yes |
| `README.md` | Result, proof guide, scope and verification | yes |
| `notes/` | Supporting research, experiments and detailed arguments as needed | yes |

An open problem has one workspace per direction, for example `bomega_fpc_exists` and `bomega_fpc_not_exists`. Proving either one settles it. `targets/<family>/CATALOGUE.md` gives each problem's source, what is known, and the references.

Never edit trusted files, `targets/judge.sh`, `targets/lean.sh`, or another problem's workspaces. The /task verifier pins a digest of the trusted files, so editing them makes every later verification fail. If a definition looks wrong or a statement seems mis-formalized, don't work around it. Record it under "Definition issues" in your notes and say so in your reply.

When workspaces share proof helpers, maintain the canonical modules under `targets/<family>/shared/Proofs/` and use the family’s sync script, where available, to refresh the workspace copies.

## Each round

1. **Read the workspace's `README.md` and `notes/`** if present. For ongoing work, use `targets/<family>/<id>/notes/research.md` with the template below. Consult legacy family-level notes for earlier work, but keep new material inside the proof workspace.
2. **Read the statement and its context:** `Challenge.lean`, every `Support/` file it imports, and your existing `Submission/` helpers. The trusted lemmas are already proved, so use them.
3. **Pick the next step:** the most promising open lead in the notes. Never repeat a recorded dead end without a new reason.
4. **Work** (see Methods). Compile often with `bash targets/lean.sh targets/<family>/<id> [FILE]`. It builds the workspace's imports and checks `FILE` (default `Submission.lean`) in seconds.
5. **Record, then judge.** Update the notes, then run `bash targets/judge.sh targets/<family>/<id>`. The judge's verdict decides success, not your reading of the proof. Logs are in `<id>/.judge/`. On ACCEPTED, follow "If the judge accepts" below, then call `task_evaluate` if that tool exists.

Never end a round with a partial proof offered as "best effort". If the round ends without acceptance, the notes must say what was learned and what comes next. The same prompt will return.

## Methods

- **Parallelize independent tests when requested.** If the operator opts into subagents, read [`references/fanout.md`](references/fanout.md) for the dispatch limits, model, isolation, and first-round briefs. Keep proof integration, working notes, and the judge with the parent.
- **Decide the direction from evidence.** Before investing in a proof of an open problem, gather computational evidence: enumerate small terms, normalize them, search for witnesses, test candidate invariants. Use the session scratchpad for disposable scripts and `targets/<family>/<id>/notes/experiments/` for reusable ones, and record in the notes what was searched, the bounds and the result. A search that finds nothing up to size n doesn't prove absence.
- **Search the literature** with TheoremSearch (`mcp__theoremsearch__theorem_search`; use `formality: "both"`, and `tags` such as `cs.LO`) and with the catalogue's sources, looking for partial results, invariants and techniques. Cite what you use.
- **Build lemmas, not one big proof.** Put reusable results in `Submission/<Topic>.lean`, keep each compiled and free of `sorry`, and list them in the notes; they carry over between rounds. A conjectured lemma may carry `sorry` while you work on it, but the judge rejects any proof that depends on one.
- **Calibrate.** A family may include known results, such as `bomega_no_reducing_fpc`. A technique that proves them is a candidate for the open targets. Failing to prove them points at a gap in the tools or the definitions.
- **The judge's rules:** Lean 4 with the pinned Mathlib; only `propext`, `Quot.sound` and `Classical.choice` (so no `sorry`, `native_decide` or new axioms); the target statement unchanged; checked by both the Lean kernel and NanoDa.

## If the judge accepts

Solving an open problem is an extraordinary claim. Before reporting it:

1. Reread the trusted definitions and check that the proof doesn't exploit a mistake in them, such as a vacuous hypothesis or a relation that's too coarse. Write the conclusion in the notes.
2. Every accepted proof workspace needs its own top-level `README.md`, even when it shares all its helpers or has a family-level write-up. Use the structure below.
3. Report the target, the judge's verdict, the informal argument and any remaining doubt.

## Proof README structure

Use [Nour’s two-function counterexample](../../targets/open-type-theory/nour_two_function_counterexample/README.md) as the model. The README is a standalone proof guide, not a progress log.

1. **Result and exact Lean statement.** Open with a descriptive title and a bold one-sentence mathematical result. Link `Submission.lean` and show the judged declarations in a Lean code block. Include a supporting declaration only if it helps explain the result; identify which declarations the judge checks.
2. **Definitions and scope.** In a short introduction, explain the decisive hypotheses, objects and quantifier order. Link the trusted definitions and the exact source passage; distinguish a literature result, a restricted calibration, and a project extension. State explicitly what is cited rather than mechanized.
3. **Numbered proof steps.** Use headings like `## 1. Construct the witness`, with descriptive names, key equations where useful, and links to the Lean modules or lemmas proving each step. Explain how the steps discharge the conclusion, rather than listing module names alone.
4. **Proof and verification.** Link `Challenge.lean`, give the pinned `bash targets/judge.sh --expect <digest> <repo-relative workspace>` command from the repository root, and record the date, verdict, statement and axiom checks, and both kernels. Include the local `targets/lean.sh` command if useful. Link longer notes and any independent review; do not conflate a judge verdict with a mathematical review or a review of a different source snapshot. Avoid scratch paths in reproducible commands.

## Notes template

```markdown
# <id> — working notes
Status: open | evidence for <direction> | solved (<target>, judge ACCEPTED <date>)

## Current plan
## Lemmas proved (Submission/…)
## Experiments (what, bounds, result, script)
## Dead ends (approach — why it failed)
## Literature
## Definition issues
## Log (one line per round: date, what was tried, outcome)
```
