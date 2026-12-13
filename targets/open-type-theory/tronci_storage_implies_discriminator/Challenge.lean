import Support.TronciQuote

/-!
OPEN as a project extension of `tronci_storage_implies_adequacy`, not a literature problem.
Proper storage (Nour 1997, §3.1) implies a Church discriminator (Statman–Barendregt 2005,
Def. 17(iii)). No successor, zero test or recursive enumerability is assumed.

Siblings: `tronci_storage_successor_implies_full_adequacy`, `tronci_storage_iff_quotation`.
Definitions and sources: `Support/TronciQuote.lean` and `Support/Tronci.lean`.
-/

open Tronci

theorem tronci_storage_implies_discriminator :
    ∀ d : Nat → Term, IsNormalFamily d → HasStorageOperator d → ∃ Δ, IsDiscriminator d Δ := by
  sorry
