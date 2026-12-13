import Submission.Basic

/-! Work modulo beta for the implementation of the quoter.
Storage runs are handled separately on actual syntax. `V` may include
open terms: after building the quoter, close it by substituting I. -/
namespace Tronci.Machine
open Term

def eqv : Setoid Term := ⟨Conv, Conv.refl, Conv.symm, Conv.trans⟩
abbrev V := Quotient eqv
def v (t : Term) : V := Quotient.mk eqv t

theorem veq {x y : Term} : v x = v y ↔ Conv x y := ⟨Quotient.exact,Quotient.sound (s := eqv) (a := x) (b := y)⟩

def act : V → V → V := Quotient.lift₂ (fun x y => v (x ⬝ y))
  (fun _ _ _ _ e f => veq.mpr (both e f))
scoped infixl:100 " ⊙ " => Tronci.Machine.act

@[simp] theorem vapp (x y : Term) : v (x ⬝ y) = v x ⊙ v y := rfl

theorem cover (a : V) : ∃ t, v t = a := by
  induction a using Quotient.inductionOn with | _ x => exact ⟨x,rfl⟩
noncomputable def raw (x : V) := Classical.choose (cover x)
theorem rep (a : V) : v (raw a) = a := Classical.choose_spec (cover a)

/-- Close one representative once and for all. The substitution fixes every
closed argument and result, regardless of the representative chosen. -/
theorem close₁ (E : V) : ∃ D : Term, D.Closed ∧ ∀ x b : Term,
    x.Closed → b.Closed → E ⊙ v x = v b → Conv (D ⬝ x) b := by
  let σ := fun _ : Nat => I
  refine ⟨(raw E).subst σ, fun _ => fresh_sub _ (fun _ => ic _), ?_⟩
  intro x b hx hb test
  have eq : Conv (raw E ⬝ x) b := veq.mp (by rw [vapp,rep,test])
  simpa only [Term.subst,hx.subst,hb.subst] using cv_sub eq σ

/-- Close one representative of a binary program once and for all. The substitution
fixes every closed argument and result, regardless of the representative chosen. -/
theorem close₂ (E : V) : ∃ D : Term, D.Closed ∧ ∀ x y b : Term,
    x.Closed → y.Closed → b.Closed → E ⊙ v x ⊙ v y = v b → Conv (D ⬝ x ⬝ y) b := by
  let σ := fun _ : Nat => I
  refine ⟨(raw E).subst σ, fun _ => fresh_sub _ (fun _ => ic _), ?_⟩
  intro x y b hx hy hb test
  have eq : Conv (raw E ⬝ x ⬝ y) b := veq.mp (by rw [vapp,vapp,rep,test])
  simpa only [Term.subst,hx.subst,hy.subst,hb.subst] using cv_sub eq σ

noncomputable def sub (t : Term) (s : Nat → V) : V := v (t.subst (fun i => raw (s i)))

theorem sub_eq (t : Term) (s : Nat → V) (σ : Nat → Term) (e : ∀ i, v (σ i) = s i) :
    sub t s = v (t.subst σ) := by
  apply veq.mpr
  exact Conv_subst _ (fun i => veq.mp ((rep _).trans (e i).symm))

@[simp] theorem svar (i : Nat) (s) : sub (var i) s = s i := rep _
@[simp] theorem sapp (t u : Term) (s) : sub (t ⬝ u) s = sub t s ⊙ sub u s := rfl

theorem sclosed {t : Term} (ht : t.Closed) (s) : sub t s = v t := by
  unfold sub; rw [ht.subst]

def push {α : Type} (x : α) (s : Nat → α) : Nat → α
  | 0 => x
  | i+1 => s i

/-- Lift substitution through a lambda when the next action is a pop. -/
theorem enter (t : Term) (σ : Nat → Term) (x : Term) :
    (t.subst (up σ)).inst x = t.subst (push x σ) := by
  rw [inst,subst_subst]; congr 1; funext i
  cases i with
  | zero => rfl
  | succ i => exact inst_shift (σ i) x

theorem slam (t : Term) (s : Nat → V) (a : V) :
    sub (lam t) s ⊙ a = sub t (push a s) := by
  induction a using Quotient.inductionOn with
  | _ x =>
    let σ := fun i => raw (s i)
    change v (lam (t.subst (up σ)) ⬝ x) = _
    apply (veq.mpr (Beta.root _ _).conv).trans
    rw [enter]
    symm
    apply sub_eq
    rintro (_|i)
    · rfl
    · exact rep _

@[simp] theorem it (a : V) : v I ⊙ a = a := by
  induction a using Quotient.inductionOn with | _ x => exact veq.mpr (ident _)
@[simp] theorem kt (a b : V) : v T ⊙ a ⊙ b = a := by
  induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y => exact veq.mpr (yes _ _)
@[simp] theorem kf (a b : V) : v F ⊙ a ⊙ b = b := by
  induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y => exact veq.mpr (no _ _)

def comb := lam (lam (lam (var 2 ⬝ var 0 ⬝ (var 1 ⬝ var 0))))

theorem sc (a b c : V) : v comb ⊙ a ⊙ b ⊙ c = a ⊙ c ⊙ (b ⊙ c) := by
  rw [← sclosed (t := comb) (by simp [comb, Closed, Fresh]) (fun _ => a)]
  simp only [comb,slam,sapp,svar,push]

/-- Bracket abstraction over the beta algebra. Constants may themselves be
any classes. Bound variables count backwards from the last argument. -/
inductive Expr
  | arg (i : Nat)
  | val (x : V)
  | ap (x y : Expr)
scoped infixl:100 " ◇ " => Tronci.Machine.Expr.ap
open Expr

def Expr.abs : Expr → Expr
  | arg 0 => val (v I)
  | arg (i+1) => val (v T) ◇ arg i
  | val a => val (v T ⊙ a)
  | ap x y => val (v comb) ◇ x.abs ◇ y.abs

noncomputable section

def Expr.eval (ρ : Nat → V) : Expr → V
  | arg i => ρ i
  | val a => a
  | ap x y => x.eval ρ ⊙ y.eval ρ

theorem Expr.eval_abs (x : Expr) (ρ : Nat → V) (a : V) :
    x.abs.eval ρ ⊙ a = x.eval (push a ρ) := by
  induction x with
  | arg i => cases i <;> simp [abs,eval,push]
  | val => simp [abs,eval]
  | ap x y ih ik => simp only [abs,eval,sc,ih,ik]

def bind : Nat → Expr → Expr
  | 0, x => x
  | n+1, x => (bind n x).abs

def fn (n : Nat) (x : Expr) : V := (bind n x).eval (fun _ => v I)

theorem apply_bind (n : Nat) (x : Expr) (ρ : Nat → V) (a : V) :
    (bind (n+1) x).eval ρ ⊙ a = (bind n x).eval (push a ρ) := Expr.eval_abs _ _ _

-- Avoid unfolding bind under a partial application.
@[simp] theorem eval0 (x : Expr) (ρ : Nat → V) : (bind 0 x).eval ρ = x.eval ρ := rfl

def loopAux := fn 2 (arg 1 ◇ (arg 0 ◇ arg 0))
def fix (x : V) := loopAux ⊙ x ⊙ (loopAux ⊙ x)

theorem fix_eq (x : V) : fix x = x ⊙ fix x := by
  have e (a b : V) : loopAux ⊙ a ⊙ b = a ⊙ (b ⊙ b) := by
    simp only [loopAux,fn,apply_bind,eval0,eval,push]
  exact e _ _

def spine (t : V) (l : List V) : V := l.foldl act t
@[simp] theorem snil (x) : spine x [] = x := rfl
@[simp] theorem scons (x y l) : spine x (y::l) = spine (x ⊙ y) l := rfl
theorem scat (x l r) : spine x (l ++ r) = spine (spine x l) r := List.foldl_append

end
end Tronci.Machine
