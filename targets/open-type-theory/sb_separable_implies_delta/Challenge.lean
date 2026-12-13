import Support.StatmanBarendregt

/-!
KNOWN calibration: Statman–Barendregt (2005), Defs. 6 and 17(iii), Theorem 20 (v) ⇒ (iii).
Compare the labels with equality on Church numerals as in the proof of (v) ⇒ (i).
This direction does not need the V-set's enumerability, unlike `sb_delta_implies_separable`.
-/

open Tronci StatmanBarendregt

theorem sb_separable_implies_delta :
    ∀ d : Nat → Term, IsNormalFamily d → Separable d → ∃ Δ, IsDiscriminator d Δ := by
  sorry
