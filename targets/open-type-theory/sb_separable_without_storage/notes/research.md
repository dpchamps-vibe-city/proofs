# sb_separable_without_storage — working notes

Status: solved (`sb_separable_without_storage`, pinned judge ACCEPTED 2026-12-14 UTC).

## Current plan

Use the same two-column diagonal as `sb_delta_without_storage` but prove separation directly. Its existential result hides the family and would give only δ. The reusable facts are `SBDelta.Tagged.missed`, `family` and `project`, not the conclusion of that theorem.

## Lemmas proved (Submission/…)

- [SeparableWithoutStorage.lean](../Submission/SeparableWithoutStorage.lean): `SBDelta.Tagged.separator` works for *every* choice of one pair per tag, with identity labels. `sb_separable_without_storage` specializes to a choice missed at row `i` by program `i`.
- [TermListing.lean](../Submission/TermListing.lean) lists all finite syntax, including all closed candidates. [TaggedIdentity.lean](../Submission/TaggedIdentity.lean) supplies the two options in each row. Its local impossibility proof uses [EtaStorage.lean](../Submission/EtaStorage.lean), not storage ⇒ δ.
- The canonical [module](../../shared/Proofs/Tronci/Submission/SeparableWithoutStorage.lean) also supplies `sb_classification` with this witness via the family sync script.

## Experiments (what, bounds, result, script)

A disposable Python check on de Bruijn trees tried all 1,024 choices on tags `0,…,9`. In all 10,240 applications, four spine contractions of `(λx.x T) ⟨cᵢ,p⟩` returned the exact tree `cᵢ`; the ten trees in each selection were distinct. This checks the step-first numeral convention and projection only. For the three-run obstruction see the [earlier finite simulation](../../sb_delta_without_storage/notes/research.md#experiments-what-bounds-result-script). Neither finite check is used as a proof.

## Dead ends

No search for an effective choice is needed. In fact an effective λ-enumeration of the chosen range would give storage by separation ⇒ δ and enumerability + δ ⇒ storage.

## Literature

- Statman–Barendregt (2005), [Def. 1](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L26), [Remark 3.4](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L82), [Def. 6](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L140): use `cᵢ` and pairing, and injective Church labels modulo β.
- Nour (1997), [§3.1](../../sources/nour-arxiv-0905.0574.txt#L283): the proper storage quantifier order. This is a project extension to families without numeral-system operations.
- TheoremSearch (`both`, `cs.LO`, Statman–Barendregt / Church discriminator / storage) returned e.g. [Brunel–Terui, Prop. 2.4](https://arxiv.org/abs/1005.0524) mentioning the η pair in a typed setting, not this implication. The construction is from the project's [δ-without-storage proof](../../sb_delta_without_storage/README.md).

## Definition issues

None found on rereading the trusted definitions after acceptance.

- `IsNormalFamily` asks for closed, fully β-normal, syntactically distinct representatives. The two payloads are η-related but different β-normal forms. Only one is selected per tag. `IsSeparator` asks for one closed term, not a choice of terms indexed by the input. The projection is fixed independently of `pick`, and `id` is injective. `isSeparator_iff` extends this test to the full closed β-range.
- `IsStorageOperator` asks for head reduction to the same syntax `f τ` on every presentation, not just conversion to it. The arbitrary-continuation form used by `missed` is proved equivalent in `isStorageOperator_iff`. No step under `f` can erase a residual mark, and neither normality of `τ` nor an η-rule is assumed. The two marked trials are closed, so there is no hidden freshness restriction.
- `Term.exists_listing` covers even open terms and therefore all closed candidates. The choice of column is a function in Lean; no λ-enumerator of the family is assumed.

## Log

- 2026-12-14 UTC: Checked first projection on finite families; added the uniform separator and diagonal proof. `lean.sh` and `sync.sh --check` passed. The [pinned judge](../README.md#proof-and-verification) ACCEPTED (statement, axioms, Lean default and NanoDa).
