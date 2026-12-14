import Submission.Scan

/-!
KNOWN calibration: Statman–Barendregt (2005), Theorem 20 (v) ⇒ (i), with the λ-enumerator
of Lemma 11. Def. 9 asks for an adequate enumeration of exactly the same set modulo β,
not operations in the given order. Converse: `sb_adequate_implies_separable`.
-/

open Tronci StatmanBarendregt

theorem sb_separable_implies_adequate :
    ∀ d : Nat → Term, IsNormalFamily d → LambdaEnumerable d →
      Separable d → HasAdequateEnumeration d := by
  rintro d hd ⟨E, he⟩ sep
  obtain ⟨Δ, hΔ⟩ := SBEnum.discriminator hd.closed sep
  obtain ⟨p, D, f, bij, h⟩ := SBEnum.ranked hd he hΔ
  have test : IsDiscriminator (d ∘ p) Δ := by
    refine ⟨hΔ.1, fun m n => ?_⟩
    simpa only [Function.comp_apply, bij.1.eq_iff] using hΔ.2 (p m) (p n)
  apply (hasAdequateEnumeration_iff hd).mpr
  exact ⟨p, bij, ⟨fun n => hd.normal _, fun n => hd.closed _, hd.distinct.comp bij.1,
    ⟨_, h.successor⟩, ⟨_, test.zeroTest (hd.closed _)⟩⟩, _, h.predecessor⟩
