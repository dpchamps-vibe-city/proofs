# Complete classification of storage, separability, Church δ and enumeration

**Normal families realize exactly six profiles of proper storage, separability, Church δ and λ-enumerability; for numeral systems, Church δ is equivalent to adequacy in the given order.** An adequate enumeration of the underlying set exists exactly when the family has both proper storage and a λ-enumerator.

[**Read the informal proof: When does an equality test suffice?**](INFORMAL_PROOF.md) It derives the implications, constructs all six witnesses, and explains why a lock and key can test equality without supplying a numerical label.

The judge checks the single declaration `sb_classification`. [Submission.lean](Submission.lean) gives this name to [`SBComplete.classification`](Submission/CompleteClassification.lean), which combines the original implications and witnesses with both conclusions of [sb_profiles](../sb_profiles/README.md):

```lean
theorem sb_classification :
    (∀ d : Nat → Term, IsNormalFamily d →
      (HasStorageOperator d ↔ HasKrivineStorageOperator d) ∧
      (HasKrivineStorageOperator d ↔ ∃ Q, IsQuoter d Q) ∧
      (HasStorageOperator d → Separable d) ∧
      (Separable d → ∃ Δ, IsDiscriminator d Δ) ∧
      (LambdaEnumerable d → (∃ Δ, IsDiscriminator d Δ) → HasStorageOperator d) ∧
      (HasAdequateEnumeration d ↔ HasStorageOperator d ∧ LambdaEnumerable d)) ∧
    (∀ d : Nat → Term, IsNumeralSystem d → (HasStorageOperator d ↔ IsAdequate d)) ∧
    (∀ d : Nat → Term, IsNormalFamily d → (∃ S, IsSuccessor d S) → HasStorageOperator d →
      ∃ P Z, IsPredecessor d P ∧ IsZeroTest d Z) ∧
    (∃ d : Nat → Term, IsNormalFamily d ∧ Separable d ∧ ¬ HasStorageOperator d) ∧
    (∃ d : Nat → Term, IsNormalFamily d ∧ (∃ Δ, IsDiscriminator d Δ) ∧ ¬ Separable d) ∧
    (∃ d : Nat → Term, IsNormalFamily d ∧ HasStorageOperator d ∧ ¬ LambdaEnumerable d) ∧
    (∃ d : Nat → Term, IsNumeralSystem d ∧ LambdaEnumerable d ∧ ¬ ∃ Δ, IsDiscriminator d Δ) ∧
    (∀ s p δ e : Prop,
      (∃ d : Nat → Term, IsNormalFamily d ∧ (HasStorageOperator d ↔ s) ∧
        (Separable d ↔ p) ∧ ((∃ Δ, IsDiscriminator d Δ) ↔ δ) ∧ (LambdaEnumerable d ↔ e)) ↔
      ((s → p) ∧ (p → δ) ∧ (e → δ → s))) ∧
    (∀ d : Nat → Term, IsNumeralSystem d → (IsAdequate d ↔ ∃ Δ, IsDiscriminator d Δ))
```

## Definitions and scope

[Statman–Barendregt (2005), Theorem 20](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L414) equates adequate enumeration, a Church discriminator and separability for infinite recursively enumerable β-closed sets. Here the set is the [β-closure among closed terms](Support/StatmanBarendregt.lean#L57) of a [normal family](Support/TronciQuote.lean#L46). We take the λ-term side of [Lemma 11](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L237) as an explicit condition: a single closed `E` must enumerate exactly these classes on inputs `cₖ = λf x.fᵏ x`. Repetition and reordering are allowed. The equivalence with recursive enumerability on codes and the Ershov-morphism clauses are cited, not mechanized. The storage comparisons and witnesses are project results.

There are two notions of adequacy:

- [Definition 9](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L219) asks for closed `O,S,Z,P` whose iterates `Sⁿ O` cover exactly the set, with zero test and predecessor on those iterates. [HasAdequateEnumeration](Support/StatmanBarendregt.lean#L194) allows a permutation of the supplied order.
- [Nour (1997), §3.1](../sources/nour-arxiv-0905.0574.txt#L240) starts with a [numeral system](Support/Tronci.lean#L143), already equipped with successor and zero test in the supplied order. `IsAdequate` asks for a predecessor **in that order**. Neither predicate constrains the predecessor at zero.

## 1. From storage to a discriminator, without enumeration

[Proper storage](Support/Tronci.lean#L164) fixes a closed `τₙ =β dₙ` before quantifying over all presentations `θ =β dₙ`, even open ones. For fresh `f`, `O θ f` must head-reduce to `f τₙ`. [Krivine storage](Support/TronciKrivine.lean#L45) allows a fixed open template convertible to `dₙ` before substitution, and delivers an instance of that template. See [Nour’s proper definition](../sources/nour-arxiv-0905.0574.txt#L283) and [*On Storage Operators*, §§3–4](../sources/nour-arxiv-0905.1099.txt#L271).

[StorageEquivalences](Submission/StorageEquivalences.lean) passes from proper to Krivine storage by identity substitution. From a Krivine operator the [reader](Submission/KReader.lean) and [re-encoder](Submission/Recode.lean) construct one closed `Q` with `Q θ =β syntaxCode(dₙ)`. It quotes the [normal form](Support/TronciQuote.lean#L184), not the presentation. Conversely [StoreTree](Submission/StoreTree.lean) traverses a quotation to deliver a fixed closed representative by head reduction. This compares **existence**, not individual operators.

[QuotationImpliesSeparable](Submission/QuotationImpliesSeparable.lean) folds the syntax tree to an injective numerical code: variables, abstractions and applications have distinct residues modulo three, and application pairs its two subtree codes. [SeparableImpliesDelta](Submission/SeparableImpliesDelta.lean) compares the resulting Church labels. By [Definition 6](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L140) labels need only be injective, so equality of labels is exactly the [δ test](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L378).

## 2. Recover storage and characterize adequate enumeration

Given `E` and `Δ`, [first-hit search](Submission/FirstHit.lean) tries `E c₀, E c₁, …` until `Δ` reports a match. Coverage guarantees a hit; no extraneous outputs means the test is always on its domain. [DeltaImpliesStorage](Submission/DeltaImpliesStorage.lean) uses [Church storage](Submission/StorageBridge.lean) on that index, passing a fixed application of the enumerator to the continuation. The result is fixed syntax, not just a term convertible to the answer.

- **Adequate enumeration ⇒ storage and enumeration.** The iterates give [the enumerator `λn.n S O`](Support/StatmanBarendregt.lean#L251). [Counting back to zero](Submission/AdequateImpliesSeparable.lean) labels each iterate by its index. Comparing labels gives δ, so the preceding search supplies storage.
- **Storage and enumeration ⇒ adequate enumeration.** Step 1 supplies a separator. [SeparableImpliesAdequate](Submission/SeparableImpliesAdequate.lean) orders classes by their first positions in `E`. [Scanning](Submission/Scan.lean) between consecutive such positions skips repeats in both directions, giving successor and predecessor. Comparing with the first class gives a zero test. The [reindexing lemma](Support/StatmanBarendregt.lean#L220) yields exactly the required β-closure.

## 3. Keep the given order when a successor is available

[StorageSuccessorImpliesFullAdequacy](Submission/StorageSuccessorImpliesFullAdequacy.lean) obtains a discriminator from storage. For `dₙ₊₁`, search the iterates from `d₀` until the successor of the current term matches the input; return the current term. `Δ d₀` tests zero. This uses no prior zero test.

For a numeral system the [predecessor implication](Submission/StorageImpliesAdequacy.lean) and [converse](Submission/AdequacyImpliesStorage.lean) give the equivalence. The latter proves [Nour’s Theorem 8](../sources/nour-arxiv-0905.0574.txt#L296) by counting down and using Church storage to deliver `Sⁿ d₀`.

## 4. Four witnesses distinguish the conditions

| Witness | Why it works |
|---|---|
| [Separation without storage](Submission/SeparableWithoutStorage.lean) | First projection reads `cᵢ`. At each tag choose a payload the corresponding candidate operator fails to store. [Proof guide](../sb_separable_without_storage/README.md). |
| [δ without separation](Submission/DeltaWithoutSeparation.lean) | A candidate separator either fails to give a number or gives the same number to two chosen lock–key pairs. A shared tag still permits δ: each lock accepts its own key and rejects the other. [Proof guide](../sb_delta_without_separation/README.md). |
| [Storage without enumeration](Submission/StorageWithoutEnumeration.lean) | Select one of Church `2i, 2i+1` per row to make enumerator `i` omit a selected class or include an excluded one. Church storage restricts to the selection. |
| [Enumeration without δ](Submission/EnumerationWithoutDelta.lean) | A [nonadequate numeral system](Submission/NonadequateNumeralSystem.lean) is enumerated by its successor. A δ would yield storage by Step 2, then a predecessor by Step 3. |

## 5. Complete the classification

Write the bits in the order proper storage `s`, separability `p`, Church discrimination `δ`, λ-enumerability `e`. Steps 1–2 give `s → p`, `p → δ` and `e ∧ δ → s`. [`SBComplete.profiles`](Submission/CompleteClassification.lean) proves sufficiency by choosing one family for all four requested bits:

- **Storage:** `p` and `δ` hold. [Church numerals](Submission/Church.lean) give `1111`; the diagonal Church subfamily gives `1110`.
- **δ without storage:** enumeration is impossible. The tagged terms give `0110` and the lock–key pairs give `0010`.
- **No δ:** neither separation nor storage can hold. The nonadequate numeral system gives `0001`. To get `0000`, combine its failure of δ with failure of enumeration as follows.

Let `a` have profile `0001` and `b` have profile `1110`. Interleave `u₂ₙ = ⟨T,aₙ⟩` and `u₂ₙ₊₁ = ⟨F,bₙ⟩`, using [Definition 1(v)](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L37) pairs `⟨t,x⟩ = λz.z t x`. [TaggedUnion.lean](Submission/TaggedUnion.lean) proves normality, closedness and injectivity, then two reductions used by `SBComplete.neither`:

1. A discriminator `Δ` for `u` would give `λx y. Δ ⟨T,x⟩ ⟨T,y⟩` for `a`, since `2m = 2n` iff `m = n`.
2. An enumerator `E` for `u` would give `λk. E k (λt y. t b₀ y)` for `b`. Every left output becomes `b₀`, and all right outputs retain their payloads. This introduces only allowed repetitions and misses no class.

Finally, a numeral system has the [enumerator `λk.k S d₀`](Submission/EnumerationWithoutDelta.lean) by successor iteration. Thus δ gives storage by Step 2 and a predecessor in the supplied order by Step 3. Conversely, given-order adequacy gives storage and hence δ. No reindexing is used.

## Proof and verification

[Amended challenge](Challenge.lean) · [Complete assembly](Submission/CompleteClassification.lean) · [Research notes](notes/research.md)

The [original theorem](../shared/Proofs/Tronci/Submission/Classification.lean) did not include the last two clauses. Its joint pin `d29da68a017f674521c3fe02d0d864174558d33bb227cf8fc9b5fd58d5694b89` with `sb_separable_without_storage` and its standalone pin `c8b3d31940963bd20c8fcd5e74911965b692b5ebeb7a1c0edac76a65bccb8210` are **superseded**.

On 2026-12-14 UTC the pinned judge **ACCEPTED** the amended `sb_classification`, including both profile clauses. Statement comparison, the permitted-axiom check (`propext`, `Quot.sound`, `Classical.choice`), the Lean default kernel and NanoDa all passed. To reproduce from the repository root:

```sh
ws=targets/open-type-theory/sb_classification
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 8a81ad4d29dbdfaef8724712443ac0abc8e3df74fefce60537bfd512f4787ed9 "$ws"
```
