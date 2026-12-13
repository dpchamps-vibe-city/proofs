import Submission.Delta

/-!
KNOWN calibration: Statman–Barendregt (2005), Defs. 6 and 17(iii), Theorem 20 (v) ⇒ (iii).
Compare the labels with equality on Church numerals as in the proof of (v) ⇒ (i).
This direction does not need the V-set's enumerability, unlike `sb_delta_implies_separable`.

A separator `D` of a closed β-normal family `d` sends the representatives to Church
numerals `c (label n)` with an injective label.  The closed `SBDelta.eqNum` decides
Church-numeral equality by zero-testing both truncated differences using the standard predecessor `SBDelta.cPred`. Wrapping it around `D`
gives a closed discriminator whose correctness follows from injectivity of the label.
-/

open Tronci Tronci.Term StatmanBarendregt

theorem sb_separable_implies_delta :
    ∀ d : Nat → Term, IsNormalFamily d → Separable d → ∃ Δ, IsDiscriminator d Δ := by
  intro d hd hsep
  rcases hsep with ⟨D, hD⟩
  rcases hD with ⟨hDclosed, label, hinj, out⟩
  let Δ : Term := lam (lam (SBDelta.eqNum ⬝ (D ⬝ var 1) ⬝ (D ⬝ var 0)))
  refine ⟨Δ, ?_⟩
  constructor
  · intro i
    change (SBDelta.eqNum ⬝ (D ⬝ var 1) ⬝ (D ⬝ var 0)).Fresh (i + 2)
    simp [Fresh, T, F, hDclosed (i + 2)]
  · intro m n
    have h1 : Conv (Δ ⬝ d m ⬝ d n) (SBDelta.eqNum ⬝ (D ⬝ d m) ⬝ (D ⬝ d n)) := by
      have h1a0 := (Beta.root (lam (SBDelta.eqNum ⬝ (D ⬝ var 1) ⬝ (D ⬝ var 0))) (d m)).conv
      have h1a : Conv (Δ ⬝ d m) (lam (SBDelta.eqNum ⬝ (D ⬝ d m) ⬝ (D ⬝ var 0))) := by
        simpa [Δ, SBDelta.eqNum, SBDelta.cZ, SBDelta.cPred, SBDelta.cG, SBDelta.cK,
          SBDelta.cI, T, F, Term.inst, Term.subst, Term.up, Term.single, Term.rename,
          hDclosed.subst, (hd.closed m).rename] using h1a0
      have h1b0 := (Beta.root (SBDelta.eqNum ⬝ (D ⬝ d m) ⬝ (D ⬝ var 0)) (d n)).conv
      have h1b : Conv ((lam (SBDelta.eqNum ⬝ (D ⬝ d m) ⬝ (D ⬝ var 0))) ⬝ (d n))
          (SBDelta.eqNum ⬝ (D ⬝ d m) ⬝ (D ⬝ d n)) := by
        simpa [SBDelta.eqNum, SBDelta.cZ, SBDelta.cPred, SBDelta.cG, SBDelta.cK,
          SBDelta.cI, T, F, Term.inst, Term.subst, Term.up, Term.single, Term.rename,
          hDclosed.subst, (hd.closed m).subst, (hd.closed n).subst] using h1b0
      exact (h1a.map (fun u => u ⬝ (d n)) (fun e => Beta.appL (d n) e)).trans h1b
    have p1 : Conv (SBDelta.eqNum ⬝ (D ⬝ d m)) (SBDelta.eqNum ⬝ c (label m)) :=
      (out m).map (fun t => SBDelta.eqNum ⬝ t) (fun e => Beta.appR SBDelta.eqNum e)
    have p2 : Conv ((SBDelta.eqNum ⬝ c (label m)) ⬝ (D ⬝ d n))
        (SBDelta.eqNum ⬝ c (label m) ⬝ c (label n)) :=
      (out n).map (fun t => (SBDelta.eqNum ⬝ c (label m)) ⬝ t)
        (fun e => Beta.appR (SBDelta.eqNum ⬝ c (label m)) e)
    have h2 : Conv (SBDelta.eqNum ⬝ (D ⬝ d m) ⬝ (D ⬝ d n))
        (SBDelta.eqNum ⬝ c (label m) ⬝ c (label n)) := by
      have stepA : Conv ((SBDelta.eqNum ⬝ (D ⬝ d m)) ⬝ (D ⬝ d n))
          ((SBDelta.eqNum ⬝ c (label m)) ⬝ (D ⬝ d n)) := by
        exact p1.map (fun u => u ⬝ (D ⬝ d n)) (fun e => Beta.appL (D ⬝ d n) e)
      exact stepA.trans p2
    have h3 : Conv (SBDelta.eqNum ⬝ c (label m) ⬝ c (label n))
        (if label m = label n then T else F) := SBDelta.eqNum_conv (label m) (label n)
    have h4 : Conv (SBDelta.eqNum ⬝ c (label m) ⬝ c (label n)) (if m = n then T else F) := by
      by_cases e : m = n
      · have cl : label m = label n := congrArg label e
        rw [ite_eq_left e]
        rw [ite_eq_left cl] at h3
        exact h3
      · have hne : label m ≠ label n := fun hc => e (hinj hc)
        rw [ite_eq_right e]
        rw [ite_eq_right hne] at h3
        exact h3
    exact h1.trans (h2.trans h4)
