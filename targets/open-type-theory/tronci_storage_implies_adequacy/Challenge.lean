import Support.Tronci

/-!
OPEN: E. Tronci's conjecture in the pure λ-calculus. Every numeral system with a storage
operator has a closed predecessor. See K. Nour (1997), §3.1, after Theorem 8,
<https://arxiv.org/html/0905.0574#S3.SS1>.

Opposite: `tronci_counterexample`. Known converse: `tronci_adequacy_implies_storage`.
Definitions: `Support/Tronci.lean`.
-/

open Tronci

theorem tronci_storage_implies_adequacy :
    ∀ d : Nat → Term, IsNumeralSystem d → HasStorageOperator d → IsAdequate d := by
  sorry
