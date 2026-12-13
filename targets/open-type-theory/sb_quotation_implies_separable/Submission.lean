import Support.StatmanBarendregt

/-!
OPEN as a project extension of `tronci_storage_iff_quotation`. Turn the uniform tree code
into distinct Church numerals (Statman–Barendregt 2005, Def. 6), without an enumerator.
The labels need not be the given indices. This is not a claim of Theorem 20.

Siblings: `sb_storage_equivalences`, `sb_separable_implies_delta`.
-/

open Tronci StatmanBarendregt

theorem sb_quotation_implies_separable :
    ∀ d : Nat → Term, IsNormalFamily d → (∃ Q, IsQuoter d Q) → Separable d := by
  sorry
