# Storage, separability and adequate enumeration

**For an injective family of closed β-normal terms, an adequate enumeration exists exactly when the family has both proper storage and a λ-enumerator.** Without an enumerator, storage implies separability and separability implies a Church discriminator, but neither implication reverses.

The judge checks the single declaration `sb_classification`, imported by [Submission.lean](Submission.lean) from [Classification.lean](Submission/Classification.lean):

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
    (∃ d : Nat → Term, IsNumeralSystem d ∧ LambdaEnumerable d ∧ ¬ ∃ Δ, IsDiscriminator d Δ)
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

## Proof and verification

[Challenge.lean](Challenge.lean) · [Assembly](Submission/Classification.lean) · [Research notes](notes/research.md)

On 2026-12-14 UTC the pinned judge **ACCEPTED** `sb_classification`. Statement comparison, the permitted-axiom check (`propext`, `Quot.sound`, `Classical.choice`), the Lean default kernel and NanoDa all passed. From the repository root:

```sh
ws=targets/open-type-theory/sb_classification
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect c8b3d31940963bd20c8fcd5e74911965b692b5ebeb7a1c0edac76a65bccb8210 "$ws"
```
