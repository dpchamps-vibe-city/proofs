import Support.TronciQuote

/-!
OPEN as a project extension of `tronci_storage_implies_adequacy`, not a literature problem.
Proper storage (Nour 1997, §3.1) is equivalent to uniform quotation. For every `θ =β dₙ`,
one closed `Q` must return, up to β, the fixed tree code of `dₙ`, not of `θ` or `τₙ`.

Siblings: `tronci_storage_implies_discriminator`, `tronci_storage_successor_implies_full_adequacy`.
Definitions and sources: `Support/TronciQuote.lean` and `Support/Tronci.lean`.
-/

open Tronci

theorem tronci_storage_iff_quotation :
    ∀ d : Nat → Term, IsNormalFamily d → (HasStorageOperator d ↔ ∃ Q, IsQuoter d Q) := by
  sorry
