# sb_storage_equivalences — working notes

Status: solved (judge ACCEPTED 2026-12-13)

## Current plan
Done. The proof is assembled in `Submission.lean`; see `README.md` for the argument and
the pinned verification command.

## Lemmas proved (Submission/…)
No new helpers: the submission reuses the accepted library modules (canonical in
`shared/Proofs/Tronci/Submission/`, synced to physical copies). What `Submission.lean` adds
to the challenge statement is the assembly only.

- `krivine_quoter` (inline): `HasKrivineStorageOperator d → ∃ Q, IsQuoter d Q`.
  KRead reader (`KReader.lean`) + re-encode (`Recode.lean`, `Tree.recode_eq`) + `close₁`
  (`Algebra.lean`), then transport along the presentation conversion. Everything is a Lean
  theorem in the accepted library; the assembly is the only new code.

## Experiments
None needed: this target is a corollary of the two accepted targets. The only new code path
was assembling the reader-based quoter, which is exactly the pattern used by the accepted
proper-storage quoter (`Quoter.lean` there), with the Krivine-specific reader in place.

## Dead ends (approach — why it failed)
- `app`, `var`, `Tree` direct names failed to resolve at file root; fixed by qualifying
  (`Term.var`/`Term.app`, full path for `Tree.recode`/`recode_eq`). `Expr` constructors
  need `open Expr` (as in the canonical files).
- `Recode.lean`/`Tree.lean` were missing from the import closure at first (neither the KReader
  nor the StoreTree direct imports pull them in); fixed by importing `Submission.Recode`.

## Literature
- Nour 1997 §3.1; *On Storage Operators* §§3–5 (proper vs. Krivine storage; definitions in
  trusted `Support/`).
- Statman & Barendregt 2005 (context only; no Def. 6/17 claims here).

## Definition issues
None. `IsNormalFamily` is inhabited by the Church family (`church_normalFamily`);
`IsQuoter` is genuinely β-conversion on the normal-form code (`syntaxCode_conv_iff`), not a
vacuous relation.

## Log
- 2026-12-13: Read the challenge, the three support files, and the accepted submissions of the
  two referenced targets. Assembled the four implications in `Submission.lean`; synced the
  canonical library; built cleanly; judge ACCEPTED (Lean default + NanoDa + axioms + statement
  comparison).
