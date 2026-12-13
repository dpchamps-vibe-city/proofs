# sb_storage_equivalences — working notes

Status: solved (judge ACCEPTED 2026-12-13)

## Proof dependencies
The [proof](../Submission.lean) uses **lemmas from the earlier proofs**, not just the two
accepted theorem statements. `tronci_krivine_storage_implies_adequacy` assumes a numeral
system, whereas [`KRead.reader`](../Submission/KReader.lean#L10) needs no successor or
zero test for `d`. The [diagonal check](adversarial-proofs/Checks.lean#L123) gives a
normal family with Krivine storage but no successor or λ-enumerator.

The local implication `krivine_quoter` composes that reader with `Tree.recode` and closes
the composite once via `close₁`. Unlike the proper reader in the [earlier quoter](../../tronci_storage_iff_quotation/Submission/Quoter.lean),
`KRead.reader` already normalizes, so no separate `Tree.normalize` is needed. The template
and runs are proof witnesses, not inputs. `Conv.map` with `Beta.appR` handles arbitrary
presentations. `Storage.storage_of_quoter` constructs a proper operator, and
`HasStorageOperator.krivine` closes the cycle.

## Adversarial checks
[Checks.lean](adversarial-proofs/Checks.lean) also checks uniformity across families, an
observer-name clash, failure without normality or closedness, and a normal family with
none of the three properties. See the [README](../README.md#verification) for replay.

## Dead ends (approach — why it failed)
- `app`, `var`, `Tree` direct names failed to resolve at file root; fixed by qualifying
  (`Term.var`/`Term.app`, full path for `Tree.recode`/`recode_eq`). `Expr` constructors
  need `open Expr` (as in the canonical files).
- Only `Submission.Recode` needed a new import. `Submission.Tree` was already reachable
  through `KReader → KExtract → KLazy → KPartial → Tree`.

## Literature
- Nour 1997 §3.1; *On Storage Operators* §§3–5 (proper vs. Krivine storage; definitions in
  trusted `Support/`).
- Statman & Barendregt 2005 (context only; no Def. 6/17 claims here).

## Definition issues
None. `IsNormalFamily` is inhabited by the Church family (`church_normalFamily`);
`IsQuoter` is genuinely β-conversion on the normal-form code (`syntaxCode_conv_iff`), not a
vacuous relation.

## Log
- 2026-12-13: Assembled the implications in `Submission.lean`, synced the canonical library
  and obtained judge acceptance (Lean default + NanoDa + axioms + statement comparison).
- 2026-12-13: Clarified the witness order and the existence-only converse after review.
  Removed the shared `KReader → Equality` import and separated the common trial program
  from the proper-storage simulation. The negative control stages `MeterSim`, `Reader`,
  `Equality` and `Nour` only after auditing the submission's own import graph.
