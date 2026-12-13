import Support.Tronci

/-!
OPEN: negation of E. Tronci's conjecture in the pure λ-calculus. Seek a numeral system
with a storage operator but no closed predecessor (`not_tronci_iff`). See K. Nour (1997),
§3.1, after Theorem 8, <https://arxiv.org/html/0905.0574#S3.SS1>. Theorem 9 refutes only
the typed version, not this conjecture.

Opposite: `tronci_storage_implies_adequacy`. Calibration: `tronci_adequacy_implies_storage`.
Definitions: `Support/Tronci.lean`.
-/

open Tronci

theorem tronci_counterexample :
    ¬ ∀ d : Nat → Term, IsNumeralSystem d → HasStorageOperator d → IsAdequate d := by
  sorry
