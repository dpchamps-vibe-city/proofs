import Submission.Barrier

/-! Work up to beta only for the implementation of the *comparator*.
Untrusted storage runs are always handled separately on actual syntax.
`V` may include open terms: after building a comparator at V, any remaining
free variables can be closed by substituting I. -/
namespace Tronci.Machine
open Term Queries Twice Search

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

noncomputable def sub (t : Term) (s : Nat → V) : V := v (t.subst (fun i => raw (s i)))

theorem sub_eq (t : Term) (s : Nat → V) (σ : Nat → Term) (e : ∀ i, v (σ i) = s i) :
    sub t s = v (t.subst σ) := by
  apply veq.mpr
  exact Conv_subst _ (fun i => veq.mp ((rep _).trans (e i).symm))

@[simp] theorem svar (i : Nat) (s) : sub (var i) s = s i := rep _
@[simp] theorem sapp (t u : Term) (s) : sub (t ⬝ u) s = sub t s ⊙ sub u s := rfl

theorem sclosed {t : Term} (ht : t.Closed) (s) : sub t s = v t := by
  unfold sub; rw [ht.subst]

theorem ssubst (t : Term) (σ : Nat → Term) (s : Nat → V) :
    sub (t.subst σ) s = sub t (fun i => sub (σ i) s) := by
  symm
  have h := sub_eq t (fun i => sub (σ i) s)
    (fun i => (σ i).subst (fun j => raw (s j))) (fun _ => rfl)
  unfold sub at *; rw [subst_subst]; exact h

def push {α : Type} (x : α) (s : Nat → α) : Nat → α
  | 0 => x
  | i+1 => s i

theorem slam (t : Term) (s : Nat → V) (a : V) :
    sub (lam t) s ⊙ a = sub t (push a s) := by
  induction a using Quotient.inductionOn with
  | _ x =>
    let σ := fun i => raw (s i)
    change v (lam (t.subst (up σ)) ⬝ x) = _
    apply (veq.mpr (Beta.root _ _).conv).trans
    rw [inst, subst_subst]
    symm
    apply sub_eq
    rintro (_|i)
    · rfl
    · change v (((σ i).rename Nat.succ).inst x) = s i
      rw [inst_shift]; exact rep _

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
  | rawTerm (t : Term)
  | ap (x y : Expr)
scoped infixl:100 " ◇ " => Tronci.Machine.Expr.ap
open Expr

def Expr.abs : Expr → Expr
  | arg 0 => val (v I)
  | arg (i+1) => val (v T) ◇ arg i
  | val a => val (v T ⊙ a)
  | rawTerm t => rawTerm (lam t)
  | ap x y => val (v comb) ◇ x.abs ◇ y.abs

noncomputable section

def Expr.eval (ρ : Nat → V) : Expr → V
  | arg i => ρ i
  | val a => a
  | rawTerm t => sub t ρ
  | ap x y => x.eval ρ ⊙ y.eval ρ

theorem Expr.eval_abs (x : Expr) (ρ : Nat → V) (a : V) :
    x.abs.eval ρ ⊙ a = x.eval (push a ρ) := by
  induction x with
  | arg i => cases i <;> simp [abs,eval,push]
  | val => simp [abs,eval]
  | rawTerm t => exact slam t ρ a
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

theorem vapps (x : Term) (l : List Term) : v (apps x l) = spine (v x) (l.map v) := by
  induction l generalizing x with
  | nil => rfl
  | cons a _ ih => exact ih (x ⬝ a)

/-- Uniform equality is enough to finish. This interface does not require
any other definability theorem for partial recursive functions. -/
theorem adequate {d : Nat → Term} (hd : IsNumeralSystem d) (E : V)
    (test : ∀ m n, E ⊙ v (d m) ⊙ v (d n) = if m = n then v T else v F) : IsAdequate d := by
  obtain ⟨S,hS⟩ := hd.successor
  let e := fn 2 (val E ◇ arg 1 ◇ (val (v S) ◇ arg 0))
  have run (m n : Nat) : e ⊙ v (d m) ⊙ v (d n) = if m = n+1 then v T else v F := by
    have step : v S ⊙ v (d n) = v (d (n+1)) := veq.mpr (hS.2 n)
    simp only [e,fn,apply_bind,eval0,eval,push,step,test]
  let σ := fun _ : Nat => I
  let D := (raw e).subst σ
  have out (m n : Nat) : Conv (D ⬝ d m ⬝ d n) (if m = n+1 then T else F) := by
    have a : Conv (raw e ⬝ d m ⬝ d n) (if m = n+1 then T else F) := by
      apply veq.mp; simp only [vapp,rep,run]; split <;> rfl
    have b := Guards.cv_sub a σ
    by_cases h : m = n+1 <;> simpa only [h,ite_true,ite_false,not_false_eq_true,
      Term.subst, (hd.closed _).subst, tc.subst, fc.subst] using b
  exact enough hd (E := D) ⟨fun _ => fresh_sub _ (fun _ => ic _),
    fun n => by simpa using out (n+1) n, fun n k h => by simpa [Nat.ne_of_gt h] using out (n+1) k⟩
end
end Tronci.Machine
