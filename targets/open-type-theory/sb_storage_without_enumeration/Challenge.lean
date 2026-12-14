import Support.StatmanBarendregt

/-!
Project witness: proper storage need not imply λ-enumerability (the term side of
Statman–Barendregt 2005, Lemma 11), even for an injective family of closed β-normal terms.
-/

open Tronci StatmanBarendregt

theorem sb_storage_without_enumeration :
    ∃ d : Nat → Term, IsNormalFamily d ∧ HasStorageOperator d ∧ ¬ LambdaEnumerable d := by
  sorry
