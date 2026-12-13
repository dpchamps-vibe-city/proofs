import Support.StatmanBarendregt

/-!
OPEN as a Lean project extension, not a literature open question. Negative boundary of
`sb_delta_implies_storage`: drop Lemma 11's enumeration from the hypotheses. Keep the
equations of Statman–Barendregt (2005), Def. 17(iii), and proper storage (Nour 1997 §3.1).
See the catalogue for the diagonal argument using Nour (1996), §3, padded identities.
-/

open Tronci

theorem sb_delta_without_storage :
    ∃ d : Nat → Term, IsNormalFamily d ∧ (∃ Δ, IsDiscriminator d Δ) ∧ ¬ HasStorageOperator d := by
  sorry
