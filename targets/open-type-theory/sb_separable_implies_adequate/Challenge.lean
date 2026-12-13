import Support.StatmanBarendregt

/-!
KNOWN calibration: Statman–Barendregt (2005), Theorem 20 (v) ⇒ (i), with the λ-enumerator
of Lemma 11. Def. 9 asks for an adequate enumeration of exactly the same set modulo β,
not operations in the given order. Converse: `sb_adequate_implies_separable`.
-/

open Tronci StatmanBarendregt

theorem sb_separable_implies_adequate :
    ∀ d : Nat → Term, IsNormalFamily d → LambdaEnumerable d →
      Separable d → HasAdequateEnumeration d := by
  sorry
