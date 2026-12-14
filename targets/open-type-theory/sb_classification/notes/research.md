# sb_classification — working notes

Status: solved (`sb_classification`, pinned judge ACCEPTED 2026-12-14 UTC).

## Current plan

Compose named theorems in the shared library. Keep `HasAdequateEnumeration` (up to reindexing) separate from `IsAdequate` (a predecessor in the given order, for a numeral system). The new diagonal witness is imported as a proof, not assumed.

## Lemmas proved (Submission/…)

- [Classification.lean](../Submission/Classification.lean) proves `sb_classification`. [StorageEquivalences](../Submission/StorageEquivalences.lean) already supplies both steps from proper storage through Krivine storage to quotation. This avoids a second quoter construction. Use [QuotationImpliesSeparable](../Submission/QuotationImpliesSeparable.lean), [SeparableImpliesDelta](../Submission/SeparableImpliesDelta.lean) and [DeltaImpliesStorage](../Submission/DeltaImpliesStorage.lean) in sequence; only the last needs an enumerator.
- For the set equivalence use `HasAdequateEnumeration.lambdaEnumerable` and [AdequateImpliesSeparable](../Submission/AdequateImpliesSeparable.lean) in the forward direction, [SeparableImpliesAdequate](../Submission/SeparableImpliesAdequate.lean) in reverse.
- The order clauses pair [StorageImpliesAdequacy](../Submission/StorageImpliesAdequacy.lean) and [AdequacyImpliesStorage](../Submission/AdequacyImpliesStorage.lean), then use [StorageSuccessorImpliesFullAdequacy](../Submission/StorageSuccessorImpliesFullAdequacy.lean) directly.
- [SeparableWithoutStorage](../Submission/SeparableWithoutStorage.lean), [DeltaWithoutSeparation](../Submission/DeltaWithoutSeparation.lean), [StorageWithoutEnumeration](../Submission/StorageWithoutEnumeration.lean) and [EnumerationWithoutDelta](../Submission/EnumerationWithoutDelta.lean) give the four distinct existential clauses.

## Experiments (what, bounds, result, script)

A disposable Python truth-table check enumerated all 128 assignments to proper storage `S`, Krivine storage `K`, quotation `Q`, separation `P`, discrimination `D`, λ-enumeration `E`, adequate enumeration `A`. Under `S = K = Q`, `S ⇒ P ⇒ D`, `E ∧ D ⇒ S`, `A ⇒ E ∧ P` and `E ∧ P ⇒ A`, the six surviving assignments all satisfy `A ↔ S ∧ E`. This tests the propositional composition, not realizability. For the new witness see the [projection experiment](../../sb_separable_without_storage/notes/research.md#experiments-what-bounds-result-script).

## Dead ends

`sb_delta_without_storage` alone cannot supply the first witness: the next witness refutes δ ⇒ separation. Use the explicit first projection in the new theorem instead.

## Literature

- [Statman–Barendregt, Thm. 20](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L414), clauses (i), (iii), (v), with [Lemma 11](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L237) on the λ-term side. Neither the equivalence with RE on codes nor the Ershov clauses are used as proof premises.
- [Nour 1997, §3.1](../../sources/nour-arxiv-0905.0574.txt#L283), Theorem 8 and Tronci's conjecture; [*On Storage Operators*, §§3–4](../../sources/nour-arxiv-0905.1099.txt#L174) for open templates. The classification is a project synthesis. TheoremSearch (`both`, `cs.LO`, Statman–Barendregt / Church discriminator / storage) found no such synthesis among the four results; all proof ingredients are local.

## Definition issues

None found on rereading the trusted definitions after acceptance.

- `IsNormalFamily` supplies no operations. Distinct normal forms give distinct β-classes (`conv_iff`), and the Church example inhabits the hypotheses. `Separable` allows any injective labelling, not necessarily the family indices. `IsDiscriminator` tests all pairs with one closed term; both tests extend to the closed β-range.
- Proper storage fixes a closed representative before all presentations, including open ones. Krivine storage fixes a possibly open template already convertible to the representative before substitution. Both require head reduction. The equivalences concern existence, not identity of operators. `IsQuoter` uses conversion to the code of `d n`, not the syntax of the presentation or stored template.
- `IsEnumerator` requires both inclusions, not just coverage. `HasAdequateEnumeration` equates β-ranges and permits reordering; the trusted `hasAdequateEnumeration_iff` checks that interpretation. `IsNumeralSystem` adds successor and zero test but no predecessor. The separate successor-only implication does not presuppose the zero test it constructs. Neither predecessor condition constrains zero.
- The four existential witnesses are independent; no conjunction of incompatible properties on a single family is claimed. The first proof does not infer separation from δ.

## Log

- 2026-12-14 UTC: Checked the implications propositionally and assembled the named Lean results in a shared module. `lean.sh` and `sync.sh --check` passed. The [pinned judge](../README.md#proof-and-verification) ACCEPTED (statement, axioms, Lean default and NanoDa).
