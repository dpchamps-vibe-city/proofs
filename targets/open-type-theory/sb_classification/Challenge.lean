import Support.StatmanBarendregt

/-!
KNOWN: this classification assembles project results from accepted targets. It is not
Statman–Barendregt (2005), Theorem 20 (i), (iii), (v), which concerns infinite V-sets;
here λ-enumerability (Lemma 11) is explicit. Storage is in the sense of Nour (1997, §3.1).

Sources for the normal-family clauses, in order:
* `sb_storage_equivalences` gives both equivalences: proper ↔ Krivine ↔ quotation.
* `tronci_storage_iff_quotation` and `sb_quotation_implies_separable` give storage → separation.
* `sb_separable_implies_delta` gives separation → δ.
* `sb_delta_implies_storage` gives storage from λ-enumerability and δ.
* For adequate enumeration (Def. 9), `HasAdequateEnumeration.lambdaEnumerable` and
  `sb_adequate_implies_separable` give enumeration and separation, hence storage by the
  preceding two arrows. Conversely use storage → separation and `sb_separable_implies_adequate`.

For the given order, `tronci_storage_implies_adequacy` and `tronci_adequacy_implies_storage`
give the numeral-system equivalence. `tronci_storage_successor_implies_full_adequacy`
provides both predecessor and zero test from successor and storage.

The first witness, `sb_separable_without_storage`, strengthens the accepted
`sb_delta_without_storage`: its judged statement gives only δ, but `λx. x T` separates
its tagged pairs (`SBDelta.Tagged.project` in `TaggedIdentity.lean`). The other three
witnesses are `sb_delta_without_separation`, `sb_storage_without_enumeration` and
`sb_enumeration_without_delta`, respectively.

Both final clauses come from the accepted `sb_profiles`, which makes the classification
complete: normal families realize exactly the six allowed profiles, and for numeral
systems adequacy in the given order is equivalent to having a Church discriminator.
-/

open Tronci StatmanBarendregt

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
    (∀ d : Nat → Term, IsNumeralSystem d → (IsAdequate d ↔ ∃ Δ, IsDiscriminator d Δ)) := by
  sorry
