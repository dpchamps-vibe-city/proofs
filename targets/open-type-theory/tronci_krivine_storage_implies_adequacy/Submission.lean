import Support.TronciKrivine

/-!
OPEN: Tronci's conjecture for Krivine storage in the pure λ-calculus. Does a closed operator
returning instances of a fixed (possibly open) term per numeral imply a closed predecessor?
See Nour (1997), §3.1, remark and conjecture (arXiv:0905.0574), and *On Storage Operators*,
§§3–4 (arXiv:0905.1099). The accepted proper-storage proof requires closed representatives.

Opposite: `tronci_krivine_counterexample`. Calibration: `tronci_krivine_of_proper`.
-/

open Tronci

theorem tronci_krivine_storage_implies_adequacy :
    ∀ d : Nat → Term, IsNumeralSystem d → HasKrivineStorageOperator d → IsAdequate d := by
  sorry
