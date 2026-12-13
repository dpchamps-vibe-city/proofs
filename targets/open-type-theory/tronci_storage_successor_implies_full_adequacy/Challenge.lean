import Support.TronciQuote

/-!
OPEN as a project extension of `tronci_storage_implies_adequacy`, not a literature problem.
Successor and proper storage (Nour 1997, §3.1) imply full adequacy in the given order
(Statman–Barendregt 2005, Def. 9). The zero test is a conclusion, not a hypothesis.

Siblings: `tronci_storage_implies_discriminator`, `tronci_storage_iff_quotation`.
Definitions and sources: `Support/TronciQuote.lean` and `Support/Tronci.lean`.
-/

open Tronci

theorem tronci_storage_successor_implies_full_adequacy :
    ∀ d : Nat → Term, IsNormalFamily d → (∃ S, IsSuccessor d S) → HasStorageOperator d →
      ∃ P Z, IsPredecessor d P ∧ IsZeroTest d Z := by
  sorry
