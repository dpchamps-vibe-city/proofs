import Submission.Tree
import Submission.Standard

/-! Partial syntax: code for an out-of-scope variable can be *any* value,
including a divergent computation. Substitution never needs to inspect it. -/
noncomputable section
namespace Tronci.Machine.KRead
open Term Expr Quote Tree

theorem casesL (x f g h : V) : casesOnTree ⊙ (mkLam ⊙ x) ⊙ f ⊙ g ⊙ h = g ⊙ x := by
  simp [mkLam,cell,casesOnTree,dispatch,fn,apply_bind,eval0,eval,push,num,equal,ix]

theorem casesA (x y f g h : V) : casesOnTree ⊙ (mkApp ⊙ x ⊙ y) ⊙ f ⊙ g ⊙ h = h ⊙ x ⊙ y := by
  simp [mkApp,cell,casesOnTree,dispatch,fn,apply_bind,eval0,eval,push,num,equal,ix]

theorem walkL (m u e x : V) :
    walk m u ⊙ (mkLam ⊙ x) ⊙ e = mkLam ⊙ (walk m u ⊙ x ⊙ (u ⊙ e)) := by
  unfold walk; rw [fold_eq,casesL]
  simp only [unaryRec,walkLam,fn,apply_bind,eval0,eval,push]

theorem walkA (m u e x y : V) : walk m u ⊙ (mkApp ⊙ x ⊙ y) ⊙ e =
    mkApp ⊙ (walk m u ⊙ x ⊙ e) ⊙ (walk m u ⊙ y ⊙ e) := by
  unfold walk; rw [fold_eq,casesA]
  simp only [binaryRec,walkApp,fn,apply_bind,eval0,eval,push]

inductive Part : Nat → Term → V → Prop
  | var {n i} : Part n (.var i) (text (.var i))
  | hole {n i x} : n ≤ i → Part n (.var i) x
  | lam {n s x} : Part (n+1) s x → Part n (.lam s) (mkLam ⊙ x)
  | app {n a b x y} : Part n a x → Part n b y → Part n (a ⬝ b) (mkApp ⊙ x ⊙ y)

namespace Part
variable {n m : Nat} {s t : Term} {x y : V}

theorem weaken (h : Part n s x) (ρ : Nat → Nat) (inScope : ∀ i, i < n → ρ i < m)
    (outScope : ∀ i, n ≤ i → m ≤ ρ i) (e : V) (k : ∀ i, e ⊙ num i = num (ρ i)) :
    Part m (s.rename ρ) (ren ⊙ x ⊙ e) := by
  unfold ren
  induction h generalizing ρ e m with
  | var => rw [walk_var,k,var_eq]; exact .var
  | hole l => exact .hole (outScope _ l)
  | app _ _ ih ik => rw [walkA]; exact .app (ih _ inScope outScope _ k) (ik _ inScope outScope _ k)
  | lam _ ih =>
    rw [walkL]; apply Part.lam
    apply ih (upRen ρ)
    · rintro (_|i) l
      · exact Nat.zero_lt_succ _
      · exact Nat.succ_lt_succ (inScope _ (by omega))
    · rintro (_|i) l
      · omega
      · exact Nat.succ_le_succ (outScope _ (by omega))
    · rintro (_|i)
      · exact lift_zero _ _ _
      · rw [lift_succ,k,next_eq]; rfl

theorem shift_code (h : Part n s x) : Part (n+1) (s.rename Nat.succ) (shift ⊙ x) := by
  simp only [shift,fn,apply_bind,eval0,eval,push]
  exact h.weaken _ (fun _ => Nat.succ_lt_succ) (fun _ => Nat.succ_le_succ) _ next_eq

theorem substitute (h : Part n s x) (σ : Nat → Term) (e : V)
    (g : ∀ i, Part m (σ i) (e ⊙ num i)) (f : ∀ i, n ≤ i → ∃ j, m ≤ j ∧ σ i = Term.var j) :
    Part m (s.subst σ) (replace ⊙ x ⊙ e) := by
  unfold replace
  induction h generalizing σ e m with
  | var => rw [walk_var,it]; exact g _
  | hole l =>
    obtain ⟨j,le,eq⟩ := f _ l
    rw [Term.subst,eq]; exact .hole le
  | app _ _ ih ik => rw [walkA]; exact .app (ih _ _ g f) (ik _ _ g f)
  | lam _ ih =>
    rw [walkL]; apply Part.lam
    apply ih (up σ)
    · rintro (_|i)
      · rw [lift_zero]; exact .var
      · rw [lift_succ]; exact (g i).shift_code
    · rintro (_|i) hi
      · omega
      obtain ⟨j,l,w⟩ := f i (by omega)
      exact ⟨j+1,by omega,by rw [up,w]; rfl⟩

theorem beta (h : Part (n+1) s x) (g : Part n t y) :
    Part n (s.inst t) (replace ⊙ x ⊙ (one ⊙ y)) := by
  apply h.substitute (single t)
  · rintro (_|i)
    · simp only [one,fn,apply_bind,eval0,eval,push,num,ix,nil_eq]; exact g
    · simp only [one,fn,apply_bind,eval0,eval,push,num,ix,pair_eq,kt]; exact .var
  · rintro (_|i) hi; omega; exact ⟨i,by omega,rfl⟩

/-- When a top-level code is moved under n binders its free variables
are still holes; no run-time renumbering of those codes is necessary. -/
theorem under (h : Part n s x) (ρ : Nat → Nat) (fixes : ∀ i, i < n → ρ i = i)
    (moves : ∀ i, n ≤ i → m ≤ ρ i) : Part m (s.rename ρ) x := by
  induction h generalizing ρ m with
  | @var n i =>
    by_cases l : i < n
    · rw [rename,fixes _ l]; exact .var
    · exact .hole (moves i (by omega))
  | hole l => exact .hole (moves _ l)
  | app _ _ ih ik => exact .app (ih _ fixes moves) (ik _ fixes moves)
  | lam _ ih =>
    apply Part.lam (ih (upRen ρ) ?_ ?_)
    · rintro (_|i) l
      · rfl
      · rw [upRen,fixes _ (by omega)]
    · rintro (_|i) l
      · omega
      · exact Nat.succ_le_succ (moves _ (by omega))

theorem quote (t : Term) (σ : Nat → Term) (ρ : Nat → V)
    (env : ∀ i, Part 0 (σ i) (ρ i ⊙ left)) (n : Nat) :
    Part n (t.subst (ups σ n)) ((quoteAt n t).eval ρ) := by
  induction t generalizing n with
  | var i =>
    rw [quoteAt,Term.subst]
    by_cases lt : i < n
    · rw [ite_eq_left lt,bound _ _ _ lt]; exact .var
    obtain ⟨j,rfl⟩ : ∃ j, i = j+n := ⟨i-n,by omega⟩
    rw [ite_eq_right lt,Nat.add_sub_cancel]
    have e : ups σ n (j+n) = (σ j).rename (fun i => i+n) := by
      clear lt
      induction n with
      | zero =>
        symm
        exact (subst_id _).symm.trans ((subst_rename _ _ Term.var).trans (subst_id _))
      | succ n ih =>
        change (ups σ n (j+n)).rename Nat.succ = _
        rw [ih,rename_rename]; rfl
    rw [e]
    exact (env j).under _ (by intro i h; omega) (by intro i h; omega)
  | lam _ ih => exact .lam (ih _)
  | app t u ih ik =>
    have p := Part.app (ih n) (ik n)
    simp only [mkApp,fn,apply_bind,eval0,eval,push] at p
    exact p
end Part
end Tronci.Machine.KRead
