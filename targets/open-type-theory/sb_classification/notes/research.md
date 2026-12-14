# sb_classification — working notes

Status: solved (amended `sb_classification`, pinned judge ACCEPTED 2026-12-14 UTC).

## Current plan

Compose the named theorems in the shared library and add both conclusions of `sb_profiles`. Keep `HasAdequateEnumeration` (up to reindexing) separate from `IsAdequate` (a predecessor in the given order, for a numeral system). The four witnesses and the tagged-union lemmas are imported as proofs, not assumed.

## Lemmas proved (Submission/…)

- [CompleteClassification.lean](../Submission/CompleteClassification.lean) proves `SBComplete.classification`, exposed as `sb_classification` by [Submission.lean](../Submission.lean). [StorageEquivalences](../Submission/StorageEquivalences.lean) already supplies both steps from proper storage through Krivine storage to quotation. This avoids a second quoter construction. Use [QuotationImpliesSeparable](../Submission/QuotationImpliesSeparable.lean), [SeparableImpliesDelta](../Submission/SeparableImpliesDelta.lean) and [DeltaImpliesStorage](../Submission/DeltaImpliesStorage.lean) in sequence; only the last needs an enumerator.
- For the set equivalence use `HasAdequateEnumeration.lambdaEnumerable` and [AdequateImpliesSeparable](../Submission/AdequateImpliesSeparable.lean) in the forward direction, [SeparableImpliesAdequate](../Submission/SeparableImpliesAdequate.lean) in reverse.
- The order clauses pair [StorageImpliesAdequacy](../Submission/StorageImpliesAdequacy.lean) and [AdequacyImpliesStorage](../Submission/AdequacyImpliesStorage.lean), then use [StorageSuccessorImpliesFullAdequacy](../Submission/StorageSuccessorImpliesFullAdequacy.lean) directly.
- [SeparableWithoutStorage](../Submission/SeparableWithoutStorage.lean), [DeltaWithoutSeparation](../Submission/DeltaWithoutSeparation.lean), [StorageWithoutEnumeration](../Submission/StorageWithoutEnumeration.lean) and [EnumerationWithoutDelta](../Submission/EnumerationWithoutDelta.lean) give the four distinct existential clauses.
- `SBComplete.neither` combines the non-discriminable and non-enumerable families using [TaggedUnion.lean](../Submission/TaggedUnion.lean). `SBComplete.profiles` splits on storage and δ, leaving two choices per branch. For the last clause, `given_order` and [successor iteration](../Submission/EnumerationWithoutDelta.lean) turn δ into a predecessor and conversely.

## Experiments (what, bounds, result, script)

A disposable Python truth-table check enumerated all 128 assignments to proper storage `S`, Krivine storage `K`, quotation `Q`, separation `P`, discrimination `D`, λ-enumeration `E`, adequate enumeration `A`. Under `S = K = Q`, `S ⇒ P ⇒ D`, `E ∧ D ⇒ S`, `A ⇒ E ∧ P` and `E ∧ P ⇒ A`, the six surviving assignments all satisfy `A ↔ S ∧ E`. This tests the propositional composition, not realizability. For the new witness see the [projection experiment](../../sb_separable_without_storage/notes/research.md#experiments-what-bounds-result-script).

For the amendment a second exhaustive check of the same 128 assignments used `A = S ∧ E` directly. The projections onto `(S,P,D,E)` are `0000`, `0001`, `0010`, `0110`, `1110`, `1111`, and all rows with `E` satisfy `S = P = D = A`. This does not identify set adequacy with given-order adequacy by itself. For the λ-term tests (24 tagged pairs, 144 restrictions) see the [profile experiments](../../sb_profiles/notes/research.md#experiments-what-bounds-result-script).

## Dead ends

[Submission.Profiles](../../shared/Proofs/Tronci/Submission/Profiles.lean) imports the [original classification](../../shared/Proofs/Tronci/Submission/Classification.lean), which already declares the shorter `sb_classification`. Importing it directly would prevent declaring the amended theorem of that name. The new module uses the underlying results instead, keeping the accepted `sb_profiles` workspace unchanged.

`sb_delta_without_storage` alone cannot supply the first witness: the next witness refutes δ ⇒ separation. Use the explicit first projection in the new theorem instead.

## Literature

- [Statman–Barendregt, Thm. 20](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L414), clauses (i), (iii), (v), with [Lemma 11](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L237) on the λ-term side. Neither the equivalence with RE on codes nor the Ershov clauses are used as proof premises.
- [Nour 1997, §3.1](../../sources/nour-arxiv-0905.0574.txt#L283), Theorem 8 and Tronci's conjecture; [*On Storage Operators*, §§3–4](../../sources/nour-arxiv-0905.1099.txt#L174) for open templates. The classification is a project synthesis. TheoremSearch (`both`, `cs.LO`, Statman–Barendregt / Church discriminator / storage) found no such synthesis among the four results; all proof ingredients are local.
- For the amendment, the [pair construction](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L37) and the [accepted six-profile proof](../../sb_profiles/README.md) supply the missing all-false case. A further TheoremSearch query (`both`, `cs.LO`, Tronci / storage / successor / discriminator) returned three results about encodings or normalization, not a proof of the capstone.

## Definition issues

None found on rereading the trusted definitions after acceptance of the amended statement.

- `IsNormalFamily` supplies no operations. Distinct normal forms give distinct β-classes (`conv_iff`), and the Church example inhabits the hypotheses. `Separable` allows any injective labelling, not necessarily the family indices. `IsDiscriminator` tests all pairs with one closed term; both tests extend to the closed β-range.
- Proper storage fixes a closed representative before all presentations, including open ones. Krivine storage fixes a possibly open template already convertible to the representative before substitution. Both require head reduction. The equivalences concern existence, not identity of operators. `IsQuoter` uses conversion to the code of `d n`, not the syntax of the presentation or stored template.
- `IsEnumerator` requires both inclusions, not just coverage. `HasAdequateEnumeration` equates β-ranges and permits reordering; the trusted `hasAdequateEnumeration_iff` checks that interpretation. `IsNumeralSystem` adds successor and zero test but no predecessor. The separate successor-only implication does not presuppose the zero test it constructs. Neither predecessor condition constrains zero.
- The four existential witnesses are independent; no conjunction of incompatible properties on a single family is claimed. The first proof does not infer separation from δ.
- In contrast, the profile clause realizes **all four bits on the same family** for each allowed assignment. The `0000` proof uses one closed test on the left and preserves both enumeration inclusions on the right, allowing repeats of `b₀`. The final clause uses successor iteration and the given-order equivalence, without changing the sequence.

## Log

- 2026-12-14 UTC: Original statement — checked the implications propositionally and assembled the named Lean results in a shared module. The pinned judge ACCEPTED (statement, axioms, Lean default and NanoDa).
- 2026-12-14 UTC: Amendment — added the six profiles and the equivalence of adequacy with δ, using the same shared proofs and both projections of the tagged union. `lean.sh` and `sync.sh --check` passed. The [pinned judge](../README.md#proof-and-verification) ACCEPTED the amended statement (statement comparison, axioms, Lean default and NanoDa).
