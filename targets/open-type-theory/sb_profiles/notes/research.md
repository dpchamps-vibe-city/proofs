# sb_profiles — working notes

Status: solved (`sb_profiles`, pinned judge ACCEPTED 2026-12-14 UTC).

## Current plan

Use `sb_classification` for the three implications and the given-order storage equivalence. Split first on storage, then separation, then δ. Only at the two ends of this chain is λ-enumerability free to vary. Construct the missing `0000` case by combining the obstructions from `0001` and `1110`.

## Lemmas proved (Submission/…)

- [TaggedUnion.lean](../Submission/TaggedUnion.lean): `SBProfiles.union_normal` interleaves `⟨T,aₙ⟩` and `⟨F,bₙ⟩`. The tags keep the family injective even if the summands overlap. `delta_left` restricts a discriminator along the even injection. `enumerable_right` applies a single handler to each enumerated pair, replacing left outputs by `b₀` and retaining every right output. This does not require a program computing the index of an enumerated element.
- [Profiles.lean](../Submission/Profiles.lean): `with_storage` realizes `1111` and `1110`; `without_delta` realizes `0001` and `0000`. `sb_profiles` also uses the two interior witnesses from [Classification.lean](../Submission/Classification.lean)'s imports. `SBProfiles.adequate_iff_delta` uses the enumerator obtained by successor iteration, not a reordering of the family.

## Experiments (what, bounds, result, script)

- A disposable Python truth table on all 16 vectors `(s,p,δ,e)` retained `0000`, `0001`, `0010`, `0110`, `1110`, `1111` under `s ≤ p ≤ δ` and `e·δ ≤ s`. This checks only the propositional cases.
- A scratch Python de Bruijn evaluator (closed arguments, weak head, 100 transitions per run) checked the wrappers on `aᵢ = cᵢ`, `bᵢ = c₂ᵢ₊₁` for `0 ≤ i < 12`. All 24 tagged terms were distinct despite overlap. The handler gave `b₀,bᵢ` in row `i`. With a pairing combinator standing in for Δ to expose its arguments, all 144 restrictions delivered the two expected even terms. These finite checks do not establish the negative properties of the actual witnesses.

## Dead ends

None. The suggested tagged-pair construction applies directly. Dropping left outputs by filtering would need extra search; replacing them with a fixed right element avoids it.

## Literature

- [Statman–Barendregt (2005), Def. 1(v)](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L37) supplies the pair convention. See [Def. 6](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L140), [Lemma 11](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L237), [Def. 17(iii)](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L378) and [Theorem 20](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L414). We use the λ-term side of Lemma 11 as a property, not a standing assumption. The six-profile statement is a project synthesis, not Theorem 20 itself.
- [Nour (1997), §3.1](../../sources/nour-arxiv-0905.0574.txt#L240) defines numeral systems, given-order adequacy and proper storage. The existing [classification proof](../../sb_classification/README.md) provides the storage comparison.
- TheoremSearch (`both`, `cs.LO`, Statman–Barendregt / Church discriminator / storage / lambda enumeration) returned four results on typed encodings and Böhm trees, not the profile theorem. The proof uses only local Lean results.

## Definition issues

None found on rereading the challenge and trusted definitions after acceptance.

- `IsNormalFamily` assumes neither an effective sequence nor any operations. The family is infinite, and `conv_iff` identifies equality of indices with β-conversion, not βη-conversion. In particular the tagged union cannot introduce repeated classes. Church numerals witness nonvacuity.
- `HasStorageOperator` uses the proper definition: one fixed closed representative per index before quantification over all presentations, including open ones, with head reduction. It is not weakened to mere β-conversion or to an instance of an open Krivine template.
- `IsSeparator` allows arbitrary injective Church labels. `IsDiscriminator` uses one closed test on all pairs; `delta_left` supplies one closed restriction, not a separate program per pair. Both indexed definitions extend to the closed β-range by the trusted equivalences.
- `IsEnumerator` requires both inclusions and allows repetitions. The right projection proves both: every output is in the right family, and each right class is hit. Its only hard-coded payload, `b₀`, is closed. No effective access to `b` is assumed.
- All four biconditionals are for the same family for each requested profile. The separate numeral-system clause requires a successor and zero test, not a predecessor. `IsAdequate` asks for the latter on positive indices of the supplied order, not `HasAdequateEnumeration` up to permutation.

## Log

- 2026-12-14 UTC: Checked the truth table and term wrappers, proved the tagged-union and profile results, and synced the canonical helpers. `lean.sh` and `sync.sh --check` passed. The [pinned judge](../README.md#proof-and-verification) ACCEPTED (statement, axioms, Lean default and NanoDa).
