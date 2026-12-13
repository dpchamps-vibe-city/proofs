import Support.StatmanBarendregt

/-!
KNOWN calibration: Statman–Barendregt (2005), Theorem 20 (i) ⇒ (v). Count back to zero
in the order supplied by Def. 9 (equation (1) of the proof). Those iterates already give
an enumerator, so only `sb_separable_implies_adequate` needs a separate hypothesis.
-/

open Tronci StatmanBarendregt

theorem sb_adequate_implies_separable :
    ∀ d : Nat → Term, IsNormalFamily d → HasAdequateEnumeration d → Separable d := by
  sorry
