import Support.TronciKrivine

/-!
OPEN: negation of Tronci's conjecture for Krivine storage in the pure λ-calculus. Seek a
numeral system with a Krivine storage operator but no closed predecessor (`not_tronci_krivine_iff`).
See Nour (1997), §3.1, remark and conjecture (arXiv:0905.0574), and *On Storage Operators*,
§§3–4 (arXiv:0905.1099). A non-proper operator alone is not a counterexample.

Opposite: `tronci_krivine_storage_implies_adequacy`. Calibration: `tronci_krivine_of_proper`.
-/

open Tronci

theorem tronci_krivine_counterexample :
    ¬ ∀ d : Nat → Term, IsNumeralSystem d → HasKrivineStorageOperator d → IsAdequate d := by
  sorry
