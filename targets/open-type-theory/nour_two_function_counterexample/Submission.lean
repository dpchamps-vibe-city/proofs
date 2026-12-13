import Submission.Bohm
import Submission.Represent

/-!
KNOWN refutation, catalogue #17: the effective specialization of Sierpiński's 1935 lemma.
Nour, arXiv:0905.0755 §§3–4. We target adequacy; the bridge to all arities is his
Theorem 1 (Barendregt). The calibration is `nour_bohm_separation`.
-/

open Nour

theorem nour_explicit_pair : Primrec f ∧ Primrec g ∧ ∀ d, IsNumeralSystem d →
    ((Rep d f ∧ Rep d g) ↔ Adequate d) := by
  refine ⟨prim_f, prim_g, fun d hd => ⟨?_, represent_pair hd⟩⟩
  rintro ⟨hf, hg⟩
  have ht : Rep d t := hg.comp (hf.comp (hf.comp hf))
  have hs := hg.comp ht
  have hp := hg.comp (hf.comp ht)
  have hz := hg.comp (hf.comp (hf.comp ht))
  rw [word_succ] at hs
  rw [word_pred] at hp
  rw [word_zero] at hz
  obtain ⟨P, cP, pred⟩ := hp
  -- Nour §3, Lemma 1: separate the two numeric answers by the checked §2 theorem.
  obtain ⟨B, cB, b₀, b₁⟩ := Bohm.separate (d 0) (d 1) (hd.closed 0) (hd.closed 1)
    (hd.normal 0) (hd.normal 1) (hd.distinct.ne (by decide))
  exact ⟨hs, ⟨P, cP, fun n => pred (n+1)⟩, boolean_of_numeric hz cB b₀ b₁⟩

theorem nour_two_function_counterexample : ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧
    ∀ d, IsNumeralSystem d → ((Rep d f ∧ Rep d g) ↔ Adequate d) := by
  obtain ⟨hf, hg, h⟩ := nour_explicit_pair
  exact ⟨f, g, hf.to_comp, hg.to_comp, h⟩
