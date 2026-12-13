import Support.Tronci

/-!
KNOWN (calibration): K. Nour (1997), §3.1, Theorem 8,
<https://arxiv.org/html/0905.0574#S3.SS1>. Every adequate numeral system in the pure
λ-calculus has a storage operator. Nour uses `τₙ = Sⁿ d₀`, not necessarily normal.

The open converse and its negation are `tronci_storage_implies_adequacy` and
`tronci_counterexample`. Definitions: `Support/Tronci.lean`.
-/

open Tronci

theorem tronci_adequacy_implies_storage :
    ∀ d : Nat → Term, IsNumeralSystem d → IsAdequate d → HasStorageOperator d := by
  sorry
