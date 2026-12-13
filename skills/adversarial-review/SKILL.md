---
name: adversarial-review
description: Independently review the mathematics of one proof directory. Use when asked for an adversarial review, to check whether a formalization captures the intended theorem, to audit a proof for logical shortcuts, or to try to break it with counterexamples.
---

# Adversarial review

`/skill:adversarial-review <proof-directory>` takes **one proof's top-level directory**, e.g. `targets/open-type-theory/sb_storage_equivalences`. Resolve it from the caller's working directory. If the target is missing or ambiguous, ask which proof to review.

Answer three questions: **Is it the right theorem? Is the proof sound? Can it be broken?** A kernel can certify a proof of the wrong theorem. Give separate answers.

## Scope

Review, do not repair. The only workspace outputs are `<proof-directory>/independent-review.md` and your adversarial proofs and replay material in `<proof-directory>/notes/adversarial-proofs/`. Read dependencies and sources wherever necessary, but never change the submission, definitions, README, existing research, shared library, sibling targets or harness. Do not sync, refactor or follow output symlinks outside the directory. Use the session scratchpad for builds, logs, mutations and exploratory work.

**Omit anything that does not affect mathematical correctness.** No findings about layout, imports, naming, style, performance, stale labels or prose quality. A discrepancy in prose matters only if it changes the mathematical claim. Do not manufacture minor findings to fill a report.

## 1. Does the formalization say what it claims?

- Establish the intended statement independently of the solution. Read the claim in `README.md` and `notes/`, then check the original problem and primary source, including definitions, conventions and standing assumptions. Cite the precise theorem, definition or passage. For a project extension, say which claim is the project's own. If a source is inaccessible or ambiguous, identify exactly what you could not verify.
- Restate the intended proposition and the actual elaborated proposition in ordinary mathematics. Unfold decisive definitions in `Challenge.lean`, `Support/` and their dependencies, including implicit parameters and typeclass assumptions. Compare domains, quantifier order, witness dependence, equality or reduction relations, and every hypothesis and conclusion. Check each direction of an equivalence and the scope of negations.
- Show **why** a proof of the formal statement entails the intended result. If exact equivalence is claimed, check the reverse translation too. For an encoding, check that intended objects are represented and that the relevant operations and relations are preserved and reflected as needed. Look for empty domains, contradictory assumptions, collapsed relations and conclusions built into definitions. Prove a bridge or give a separating example where the correspondence is doubtful.

For example, `∀ n, ∃ Q, P Q n` need not give `∃ Q, ∀ n, P Q n`. Locate where `Q` is chosen. Likewise, equivalence of *existence* of two kinds of operator does not imply that the same operator works for both.

## 2. Is the proof sound?

- Identify each target and permitted axiom in `config.json`. Read `Submission.lean` and trace its decisive lemmas through `Submission/` and their actual dependencies. Reconstruct the argument, concentrating on the step most likely to fail. Explain how it discharges the hard obligation. Check side conditions such as freshness, termination, uniformity, quotient descent and nonemptiness where relevant.
- Inspect the elaborated declarations, not just their printed notation. Check for shadowed predicates, a weakened goal, circular reliance on an assumed result, hidden hypotheses, admitted steps, unapproved axioms or unchecked computation. Use `#print axioms` on each target and critical lemmas. Trace a suspect dependency to the claim before calling it a defect. Legitimate tactics, previously proved lemmas and permitted classical reasoning are not loopholes; distinguish existence from an advertised effective construction.
- For harness targets, make a fresh source-only copy with the **same basename** in scratch. Include the trusted inputs, dereference support links, and copy `Submission.lean` and its helpers without cached artifacts. Run `bash targets/judge.sh --expect "$pin" "$copy"` from the repository root. Use the independently recorded pin when available; otherwise `bash targets/judge.sh --pin "$original"` identifies only the current trusted inputs. Never silently replace a mismatched pin. Check statement comparison, allowed axioms, Lean and NanoDa for the submitted solution. `--check` checks the challenge and starter, not the proof. A blocked verification is neither acceptance nor a refutation. Never run a log- or cache-writing check in the original directory.

## 3. Can it be broken?

Make concrete attempts, not a checklist of possible concerns. Start with the negation of the exact claim. For each serious attack, state what would falsify it, try to build that witness, and explain the outcome.

- Attack the strongest or least obvious step. Try degenerate instances, adversarial witnesses, distinct representations of the same object, and cases that force a witness to depend on forbidden information. Check that examples really satisfy **all** premises. When vacuity is a risk, construct a nontrivial positive instance and a negative control.
- Prefer small, independently checked Lean proofs. Test the suspect definition or lemma without invoking the result under review or a consequence that already assumes it. Label uses of the submitted theorem as applications, not independent evidence. If the exact attack fails, isolate the hypothesis or lemma that defeats it. Vary one condition at a time to test sharpness.
- A counterexample after dropping a hypothesis refutes only the stronger variant. A failed tactic, timeout or bounded search proves no impossibility. Give search bounds. If a purported counterexample conflicts with a checked theorem, reconcile the statements, assumptions and dependencies before claiming a contradiction.

## Deliver the evidence

Save **every adversarial proof you wrote** under `notes/adversarial-proofs/` in this proof directory, separate from the judged import graph. Include a reproducible replay command or minimal script that stages the sources in scratch. For Lean, run `bash targets/lean.sh "$copy" Checks.lean` with the review file staged at that relative path, and check its axioms. Verify the saved versions from a clean copy. Do not present placeholders or failed experiments as proofs. Distinguish review checks from the judge's verdict on the original submission.

Write `independent-review.md` at the proof root, even if no defect was found. On a repeat review, preserve earlier evidence and distinguish the current findings. Lead with the precise result supported by the evidence, then use these sections:

1. **Formalization fidelity** — intended vs. actual theorem, source and decisive correspondences or gaps.
2. **Proof soundness** — critical argument, assumptions, independent verification and any unresolved trust issue.
3. **Attempts to break it** — exact attacks, witnesses or blocking arguments, scope of each result, links to proofs and replay instructions.

For each mathematical defect give the exact assertion, the evidence against it, and what conclusion survives. Distinguish a refutation, a mismatch, an unverified step and a tested attack that failed. If nothing broke, say so without claiming exhaustive testing. Keep the report proportional to the evidence.

If you wrote adversarial proofs, check them in with their replay material using a path-limited Git commit of only your review artifacts. Never include unrelated staged or pre-existing edits, and never push. If you cannot isolate the files safely or commits are disallowed, leave them in place and say what remains uncommitted. Return the mathematical verdict and paths to the report and proofs.
