import Submission
import Support.StatmanBarendregt
import Submission.Equality
import Submission.Nour
import Mathlib.Tactic.DeriveCountable

/-!
Adversarial checks, not part of the judged submission. Run `bash check.sh` here.
The script stages the proper reader, its equality test and `Nour.no_test` for the negative case.
-/

namespace StorageReview
open Tronci Tronci.Term Tronci.Machine

#print axioms sb_storage_equivalences
#print axioms KRead.reader
#print axioms Tronci.Machine.Tree.recode_eq
#print axioms close₁
#print axioms Storage.storage_of_quoter

/-- Try moving Q *outside* the family quantifier and removing injectivity.
Unlike the submitted theorem, this does not allow a different Q for each d stored by O. -/
theorem uniform (O : Term) (hc : O.Closed) : ∃ Q : Term, Q.Closed ∧
    ∀ d : Nat → Term, (∀ n, (d n).Normal) → (∀ n, (d n).Closed) →
      IsKrivineStorageOperator d O → IsQuoter d Q := by
  obtain ⟨R, hR⟩ := KRead.reader O hc
  let D := fn 1 (.ap (.val Tronci.Machine.Tree.recode) (.ap (.val R) (.arg 0)))
  obtain ⟨Q, hQ, actQ⟩ := close₁ D
  refine ⟨Q, hQ, fun d hn hd hO => (isQuoter_iff d Q).mpr ⟨hQ, ?_⟩⟩
  intro n
  obtain ⟨τ, e, h⟩ := ((isKrivineStorageOperator_iff d O).mp hO).2 n
  have code := hR _ τ (hn n) (hd n) e (fun θ g => by
    obtain ⟨_, hu⟩ := h θ g
    exact ⟨_, hu (.var 0)⟩)
  apply actQ _ _ (hd n) (syntaxCode_closed _)
  simp only [D, fn, apply_bind, eval0, Expr.eval, push, code, Tronci.Machine.Tree.recode_eq]

/-- An open expansion of zero with the same free name as the reader's observer. -/
def θ := lam (church 0) ⬝ var 0

theorem clash : ¬ θ.Fresh 0 ∧ Conv θ (church 0) ∧
    ¬ IsStorageOperator church Krivine.churchStore ∧
    ∃ Q, IsQuoter church Q ∧ Conv (Q ⬝ θ) (syntaxCode (church 0)) ∧
      ¬ Conv (Q ⬝ θ) (syntaxCode θ) ∧
      IsStorageOperator church (Storage.fromQuoter Q) ∧
      ∃ τ : Term, τ.Closed ∧ HeadRed (Storage.fromQuoter Q ⬝ θ ⬝ var 0) (var 0 ⬝ τ) := by
  have c : Conv θ (church 0) := by
    simpa only [θ, inst, (church_closed 0).subst] using (Beta.root (church 0) (var 0)).conv
  obtain ⟨Q, _, q⟩ := uniform _ Krivine.churchStore_krivine.1
  have h := q church church_normal church_closed Krivine.churchStore_krivine
  have p := h.2 0 θ c
  have s := Storage.storage_of_quoter church_closed h
  refine ⟨fun z => z.2 rfl, c, ?_, Q, h, p, ?_, s, ?_⟩
  · intro hs
    obtain ⟨τ, ct, _, run⟩ := hs.2 0
    have r := run (church 0) (.refl _) 0 (church_closed 0 0)
    rw [← subst_id τ] at r
    obtain ⟨i, bad, _⟩ := Krivine.churchStore_requires_f r
    exact bad (ct i)
  · intro raw
    have no : church 0 = θ := syntaxCode_conv_iff.mp (p.symm.trans raw)
    contradiction
  · obtain ⟨τ, ct, _, run⟩ := ((isStorageOperator_iff _ _).mp s).2 0
    exact ⟨τ, ct, run θ c (var 0)⟩

/-- Drop normality only. The first two entries are different syntax in the same β-class. -/
def expanded : Nat → Term
  | 0 => lam (church 0) ⬝ church 0
  | i+1 => church i

theorem normality_matters : (∀ n, (expanded n).Closed) ∧ Function.Injective expanded ∧
    HasStorageOperator expanded ∧ HasKrivineStorageOperator expanded ∧
    ¬ ∃ Q, IsQuoter expanded Q := by
  have bridge : ∀ n, Conv (expanded n) (church (n-1)) := by
    rintro (_|n)
    · change Conv (lam (church 0) ⬝ church 0) (church 0)
      simpa only [inst, (church_closed 0).subst] using (Beta.root (church 0) (church 0)).conv
    · exact .refl _
  have hs : HasStorageOperator expanded := by
    obtain ⟨O, hO, run⟩ := church_hasStorageOperator
    refine ⟨O, hO, fun n => ?_⟩
    obtain ⟨τ, cτ, e, r⟩ := run (n-1)
    exact ⟨τ, cτ, e.trans (bridge n).symm, fun x hx => r x (hx.trans (bridge n))⟩
  refine ⟨?_, ?_, hs, hs.krivine, ?_⟩
  · rintro (_|n)
    · exact fun f => ⟨church_closed 0 (f+1), church_closed 0 f⟩
    · exact church_closed n
  · rintro (_|m) (_|n) e
    · rfl
    · contradiction
    · contradiction
    · exact congrArg Nat.succ (church_injective e)
  · rintro ⟨Q,h⟩
    have e := syntaxCode_conv_iff.mp ((h.2 0 (expanded 0) (.refl _)).symm.trans
      (h.2 1 (expanded 0) (bridge 0)))
    contradiction

/-- Drop closedness only. The template `var n` can absorb any presentation. -/
theorem closedness_matters : (∀ n, (var n).Normal) ∧ Function.Injective var ∧
    IsKrivineStorageOperator var passThrough ∧ ¬ HasStorageOperator var ∧
    ¬ ∃ Q, IsQuoter var Q := by
  refine ⟨(fun _ _ h => by cases h), fun _ _ h => Term.var.inj h, ?_, ?_, ?_⟩
  · refine ⟨passThrough_conv.1, fun n => ⟨var n, .refl _, ?_⟩⟩
    intro x _ f _ _
    exact ⟨fun _ => x, passThrough_headRed x (var f)⟩
  · rintro ⟨O, _, run⟩
    obtain ⟨τ, c, e, _⟩ := run 0
    have t : Conv τ (var 1) := by
      simpa only [c.subst, Term.subst] using cv_sub e (fun _ => var 1)
    cases (e.symm.trans t).eq_of_normal (by intro _ b; cases b) (by intro _ b; cases b)
  · rintro ⟨Q, c, h⟩
    have t : Conv (Q ⬝ var 1) (syntaxCode (var 0)) := by
      simpa only [c.subst, (syntaxCode_closed _).subst, Term.subst] using
        cv_sub (h 0 _ (.refl _)) (fun _ => var 1)
    cases syntaxCode_conv_iff.mp (t.symm.trans (h 1 _ (.refl _)))

open StatmanBarendregt

deriving instance Countable for Tronci.Term

/-- A positive case outside the earlier adequacy theorem. For each possible enumerator
Eᵢ, select the odd member of pair i iff Eᵢ outputs the even one at some Church input. -/
theorem beyondNumeralSystems : ∃ d, IsNormalFamily d ∧ ¬ LambdaEnumerable d ∧
    (¬ ∃ S, IsSuccessor d S) ∧ HasStorageOperator d ∧ HasKrivineStorageOperator d ∧
    ∃ Q, IsQuoter d Q := by
  classical
  let _ : Nonempty Term := ⟨var 0⟩
  obtain ⟨E, all⟩ := exists_surjective_nat Term
  let hits (i : Nat) := ∃ k, Conv (E i ⬝ c k) (church (2*i))
  let f (i : Nat) := if hits i then 2*i+1 else 2*i
  have bound (i : Nat) : 2*i ≤ f i ∧ f i ≤ 2*i+1 := by unfold f; split <;> omega
  have inj : Function.Injective f := by
    intro i j e; have := bound i; have := bound j; omega
  let d := church ∘ f
  have hd : IsNormalFamily d := ⟨fun _ => church_normal _, fun _ => church_closed _,
    church_injective.comp inj⟩
  have ne : ¬ LambdaEnumerable d := by
    rintro ⟨a, _, into, onto⟩
    obtain ⟨i, rfl⟩ := all a
    by_cases h : hits i
    · have odd : f i = 2*i+1 := ite_eq_left h
      obtain ⟨k, b⟩ := h
      obtain ⟨j, e⟩ := into k
      have eq : 2*i = f j := (church_normalFamily.conv_iff _ _).mp (b.symm.trans e)
      have ij : i = j := by have := bound j; omega
      subst j
      omega
    · obtain ⟨k, e⟩ := onto i
      apply h
      exact ⟨k, by simpa only [d, Function.comp_apply, f, ite_eq_right h] using e⟩
  have ns : ¬ ∃ S, IsSuccessor d S := by
    rintro ⟨S, hS⟩
    let D := lam (var 0 ⬝ S ⬝ d 0)
    have run (k) : Conv (D ⬝ c k) (d k) := by
      apply Conv.trans (Beta.root _ _).conv
      simp only [inst, subst, single, hS.1.subst, (hd.closed 0).subst]
      exact (c_iter k S (d 0)).trans (hS.iter (hd.closed 0) k).2
    exact ne ⟨D, (fun i => ⟨⟨Nat.zero_ne_add_one i, hS.1 _⟩, hd.closed 0 _⟩),
      (fun k => ⟨k, run k⟩), fun k => ⟨k, run k⟩⟩
  have h := Krivine.churchStore_krivine
  have kr : HasKrivineStorageOperator d := ⟨_, h.1, fun i => h.2 (f i)⟩
  obtain ⟨p,q⟩ := sb_storage_equivalences d hd
  exact ⟨d, hd, ne, ns, p.mpr kr, kr, q.mp kr⟩

open Tronci.Nour

/-- A negative case satisfying *all* the hypotheses. The obstruction to proper storage
uses the proper reader's equality test, not the theorem under review. -/
theorem noPadWitness : IsNormalFamily pad ∧ ¬ HasStorageOperator pad ∧
    ¬ HasKrivineStorageOperator pad ∧ ¬ ∃ Q, IsQuoter pad Q := by
  have h : IsNormalFamily pad := ⟨pad_normal, pad_closed, pad_injective⟩
  have ns : ¬ HasStorageOperator pad := by
    rintro ⟨O, ho⟩
    obtain ⟨Δ, cΔ, e⟩ := equalityFor O
    have test := e pad pad_normal pad_closed pad_injective ho 1
    let D := Δ ⬝ pad 1
    have closed : D.Closed := fun f => ⟨cΔ f, pad_closed 1 f⟩
    let t := D ⬝ var 0 ⬝ var 1 ⬝ var 2
    apply no_test t
    · have a : Conv (D ⬝ pad 1) T := by simpa [D] using test 1
      simp only [t, inst, Term.subst, closed.subst, single]
      exact (l (l a _) _).trans (yes _ _)
    · intro n
      have a : Conv (D ⬝ pad (n+2)) F := by
        simpa only [D, ite_eq_right (show 1 ≠ n+2 by omega)] using test (n+2)
      simp only [t, inst, Term.subst, closed.subst, single]
      exact (l (l a _) _).trans (no _ _)
  obtain ⟨s, q⟩ := sb_storage_equivalences _ h
  exact ⟨h, ns, ns ∘ s.mpr, ns ∘ s.mpr ∘ q.mpr⟩

#print axioms uniform
#print axioms clash
#print axioms normality_matters
#print axioms closedness_matters
#print axioms beyondNumeralSystems
#print axioms noPadWitness
end StorageReview
