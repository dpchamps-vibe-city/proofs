import Support.NourAllArities

/-!
KNOWN calibration: Barendregt's theorem as stated in Nour, arXiv:0905.0755 §3,
Theorem 1 (forward implication). Adequacy suffices to represent every total recursive
function of every finite arity. This is the implication needed by `nour_literal_refutation`.
-/

open Nour

theorem nour_adequate_implies_all_recursive :
    ∀ d, IsNumeralSystem d → Adequate d → AllRec d := by
  sorry
