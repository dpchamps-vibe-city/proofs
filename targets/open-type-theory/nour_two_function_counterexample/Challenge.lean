import Support.Nour

/-!
KNOWN refutation, catalogue #17: the effective specialization of Sierpiński's 1935 lemma.
Nour, arXiv:0905.0755 §§3–4. We target adequacy; the bridge to all arities is his
Theorem 1 (Barendregt). The calibration is `nour_bohm_separation`.
-/

open Nour

theorem nour_explicit_pair : Primrec f ∧ Primrec g ∧ ∀ d, IsNumeralSystem d →
    ((Rep d f ∧ Rep d g) ↔ Adequate d) := by
  sorry

theorem nour_two_function_counterexample : ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧
    ∀ d, IsNumeralSystem d → ((Rep d f ∧ Rep d g) ↔ Adequate d) := by
  sorry
