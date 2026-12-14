import Support.StatmanBarendregt

/-!
Project witness: λ-enumerability (Statman–Barendregt 2005, Lemma 11) does not imply
Church discrimination (Def. 17(iii)), even on a numeral system in Nour's sense.
-/

open Tronci StatmanBarendregt

theorem sb_enumeration_without_delta :
    ∃ d : Nat → Term, IsNumeralSystem d ∧ LambdaEnumerable d ∧ ¬ (∃ Δ, IsDiscriminator d Δ) := by
  sorry
