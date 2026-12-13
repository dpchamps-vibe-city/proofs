import Support.StatmanBarendregt

/-!
OPEN as a project extension of `tronci_storage_iff_quotation` and
`tronci_krivine_storage_implies_adequacy`, not a literature problem. Compare existence,
not equality of the operators (Nour 1997 §3.1; *On Storage Operators* §§3–5). No successor,
zero test or enumeration. The quoter returns the code of the normal form even on open inputs.

Next: `sb_quotation_implies_separable`. Definitions: `Support/StatmanBarendregt.lean` and imports.
-/

open Tronci

theorem sb_storage_equivalences :
    ∀ d : Nat → Term, IsNormalFamily d →
      (HasStorageOperator d ↔ HasKrivineStorageOperator d) ∧
      (HasKrivineStorageOperator d ↔ ∃ Q, IsQuoter d Q) := by
  sorry
