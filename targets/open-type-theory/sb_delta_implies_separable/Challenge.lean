import Support.StatmanBarendregt

/-!
KNOWN calibration: Statman–Barendregt (2005), Theorem 20 (iii) ⇒ (v), via first-hit
search as in (5). Use Lemma 11's λ-enumeration directly with delta, not Ershov morphisms.
Repeated entries are allowed. The converse `sb_separable_implies_delta` needs no enumerator.
-/

open Tronci StatmanBarendregt

theorem sb_delta_implies_separable :
    ∀ d : Nat → Term, IsNormalFamily d → LambdaEnumerable d →
      (∃ Δ, IsDiscriminator d Δ) → Separable d := by
  sorry
