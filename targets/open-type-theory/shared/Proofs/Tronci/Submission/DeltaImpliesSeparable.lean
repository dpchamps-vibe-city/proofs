import Submission.FirstHit

/-!
KNOWN calibration: Statman–Barendregt (2005), Theorem 20 (iii) ⇒ (v), via first-hit
search as in (5). Use Lemma 11's λ-enumeration directly with delta, not Ershov morphisms.
Repeated entries are allowed. The converse `sb_separable_implies_delta` needs no enumerator.
-/

open Tronci StatmanBarendregt

theorem sb_delta_implies_separable :
    ∀ d : Nat → Term, IsNormalFamily d → LambdaEnumerable d →
      (∃ Δ, IsDiscriminator d Δ) → Separable d := by
  intro d hd hen hdisc
  obtain ⟨E, hE⟩ := hen
  obtain ⟨Δ, hΔ⟩ := hdisc
  obtain ⟨D, label, hD, hlbl, hhit⟩ := FirstHit.firstHit d hd hE hΔ
  refine ⟨D, hD, label, ?_, hlbl⟩
  -- distinct first-hit labels come from distinct classes
  intro m n e
  apply (hd.conv_iff m n).mp
  exact ((hhit m).symm.trans (by simpa [e] using (hhit n)))
