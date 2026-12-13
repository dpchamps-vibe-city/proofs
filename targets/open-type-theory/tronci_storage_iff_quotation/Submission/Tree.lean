import Submission.Quote

/-!
# Operations on the reader's binary words

The reader produces `text t`, not the Church tree required by `IsQuoter`.
We first work entirely on the reader's representation. All the operations
below are single lambda programs, proved correct in the beta quotient `V`.
-/
noncomputable section
namespace Tronci.Machine.Tree
open Term Expr Quote Word

def num (i : Nat) := bits (ix i)
def next := cell ⊙ num 0
def mkVar := cell ⊙ num 0
def mkLam := cell ⊙ num 1
def mkApp := fn 2 (val cell ◇ val (num 2) ◇ (val cell ◇ arg 1 ◇ arg 0))

theorem next_eq (i : Nat) : next ⊙ num i = num (i+1) := rfl
theorem var_eq (i : Nat) : mkVar ⊙ num i = text (var i) := rfl
theorem lam_eq (x : Term) : mkLam ⊙ text x = text (lam x) := rfl
theorem app_eq (x y : Term) : mkApp ⊙ text x ⊙ text y = text (x ⬝ y) := by
  simp only [mkApp,fn,apply_bind,eval0,eval,push]; rfl

/-- Inspect just the outer constructor. The continuation for an application
is passed both children, not their pair. -/
def dispatch := fn 5 (
  val Quote.eq ◇ arg 1 ◇ val (num 0) ◇ (arg 4 ◇ arg 0) ◇
    (val Quote.eq ◇ arg 1 ◇ val (num 1) ◇ (arg 3 ◇ arg 0) ◇ (arg 0 ◇ val (v I) ◇ arg 2)))

def casesOnTree := fn 4 (arg 3 ◇ val (v I) ◇ (val dispatch ◇ arg 2 ◇ arg 1 ◇ arg 0))

theorem cases_var (i : Nat) (f g h : V) :
    casesOnTree ⊙ text (var i) ⊙ f ⊙ g ⊙ h = f ⊙ num i := by
  simp [casesOnTree,dispatch,fn,apply_bind,eval0,eval,push,text,lit,num,pair_eq,equal,ix]

theorem cases_lam (x : Term) (f g h : V) :
    casesOnTree ⊙ text (lam x) ⊙ f ⊙ g ⊙ h = g ⊙ text x := by
  simp [casesOnTree,dispatch,fn,apply_bind,eval0,eval,push,text,lit,num,pair_eq,equal,ix]

theorem cases_app (x y : Term) (f g h : V) :
    casesOnTree ⊙ text (x ⬝ y) ⊙ f ⊙ g ⊙ h = h ⊙ text x ⊙ text y := by
  simp [casesOnTree,dispatch,fn,apply_bind,eval0,eval,push,text,lit,num,pair_eq,equal,ix]

def unaryRec := fn 3 (arg 2 ◇ (arg 1 ◇ arg 0))
def binaryRec := fn 4 (arg 3 ◇ (arg 2 ◇ arg 1) ◇ (arg 2 ◇ arg 0))

/-- A catamorphism on the reader's representation. -/
def fold (f g h : V) := fix (fn 2 (val casesOnTree ◇ arg 0 ◇ val f ◇
  (val unaryRec ◇ val g ◇ arg 1) ◇ (val binaryRec ◇ val h ◇ arg 1)))

theorem fold_eq (f g h t : V) : fold f g h ⊙ t = casesOnTree ⊙ t ⊙ f ⊙
    (unaryRec ⊙ g ⊙ fold f g h) ⊙ (binaryRec ⊙ h ⊙ fold f g h) := by
  conv => lhs; unfold fold; rw [fix_eq]
  simp only [fold,fn,apply_bind,eval0,eval,push]

theorem fold_var (f g h : V) (i : Nat) : fold f g h ⊙ text (var i) = f ⊙ num i := by
  rw [fold_eq,cases_var]

theorem fold_lam (f g h : V) (x : Term) :
    fold f g h ⊙ text (lam x) = g ⊙ (fold f g h ⊙ text x) := by
  rw [fold_eq,cases_lam]
  simp only [unaryRec,fn,apply_bind,eval0,eval,push]

theorem fold_app (f g h : V) (x y : Term) : fold f g h ⊙ text (x ⬝ y) =
    h ⊙ (fold f g h ⊙ text x) ⊙ (fold f g h ⊙ text y) := by
  rw [fold_eq,cases_app]
  simp only [binaryRec,fn,apply_bind,eval0,eval,push]

/-! ## Capture-avoiding substitution on syntax codes

An environment is a function of a Scott index. For renaming it returns
another index, for substitution a whole tree. Both lift in the same way:
fix zero, and shift the old answers at successors.
-/

def liftTail := fn 4 (arg 3 ◇ (arg 2 ◇ arg 0))
def liftEnv (z s : V) := fn 2 (arg 0 ◇ val z ◇ (val liftTail ◇ val s ◇ arg 1))

theorem lift_zero (z s e : V) : liftEnv z s ⊙ e ⊙ num 0 = z := by
  simp only [liftEnv,fn,apply_bind,eval0,eval,push,num,ix,nil_eq]

theorem lift_succ (z s e : V) (i : Nat) :
    liftEnv z s ⊙ e ⊙ num (i+1) = s ⊙ (e ⊙ num i) := by
  simp only [liftEnv,liftTail,fn,apply_bind,eval0,eval,push,num,ix,pair_eq]

def walkVar (make : V) := fn 2 (val make ◇ (arg 0 ◇ arg 1))
def walkLam (lift : V) := fn 2 (val mkLam ◇ (arg 1 ◇ (val lift ◇ arg 0)))
def walkApp := fn 3 (val mkApp ◇ (arg 2 ◇ arg 0) ◇ (arg 1 ◇ arg 0))
def walk (make lift : V) := fold (walkVar make) (walkLam lift) walkApp

theorem walk_var (m u e : V) (i : Nat) :
    walk m u ⊙ text (var i) ⊙ e = m ⊙ (e ⊙ num i) := by
  simp only [walk,fold_var,walkVar,fn,apply_bind,eval0,eval,push]

theorem walk_lam (m u e : V) (x : Term) :
    walk m u ⊙ text (lam x) ⊙ e = mkLam ⊙ (walk m u ⊙ text x ⊙ (u ⊙ e)) := by
  simp only [walk,fold_lam,walkLam,fn,apply_bind,eval0,eval,push]

theorem walk_app (m u e : V) (x y : Term) : walk m u ⊙ text (x ⬝ y) ⊙ e =
    mkApp ⊙ (walk m u ⊙ text x ⊙ e) ⊙ (walk m u ⊙ text y ⊙ e) := by
  simp only [walk,fold_app,walkApp,fn,apply_bind,eval0,eval,push]

def ren := walk mkVar (liftEnv (num 0) next)

theorem ren_eq (t : Term) (e : V) (ρ : Nat → Nat) (he : ∀ i, e ⊙ num i = num (ρ i)) :
    ren ⊙ text t ⊙ e = text (t.rename ρ) := by
  unfold ren
  induction t generalizing e ρ with
  | var i => rw [walk_var,he,var_eq]; rfl
  | app x y ih ik => rw [walk_app,ih _ ρ he,ik _ ρ he,app_eq]; rfl
  | lam x ih =>
    rw [walk_lam,ih _ (upRen ρ),lam_eq,rename]
    rintro (_ | i)
    · exact lift_zero _ _ _
    · rw [lift_succ,he,next_eq]; rfl

def shift := fn 1 (val ren ◇ arg 0 ◇ val next)

theorem shift_eq (t : Term) : shift ⊙ text t = text (t.rename Nat.succ) := by
  simp only [shift,fn,apply_bind,eval0,eval,push]
  exact ren_eq t _ _ next_eq

def replace := walk (v I) (liftEnv (text (var 0)) shift)

theorem replace_eq (t : Term) (e : V) (σ : Nat → Term) (he : ∀ i, e ⊙ num i = text (σ i)) :
    replace ⊙ text t ⊙ e = text (t.subst σ) := by
  unfold replace
  induction t generalizing e σ with
  | var i => rw [walk_var,he,it]; rfl
  | app x y ih ik => rw [walk_app,ih _ σ he,ik _ σ he,app_eq]; rfl
  | lam x ih =>
    rw [walk_lam,ih _ (up σ),lam_eq,Term.subst]
    rintro (_ | i)
    · exact lift_zero _ _ _
    · rw [lift_succ,he,shift_eq]; rfl

def one := fn 2 (arg 0 ◇ arg 1 ◇ (val (v T) ◇ val mkVar))

theorem contract (x y : Term) :
    replace ⊙ text x ⊙ (one ⊙ text y) = text (x.inst y) := by
  apply replace_eq x _ (single y)
  rintro (_ | i)
  · simp only [one,fn,apply_bind,eval0,eval,push,num,ix,nil_eq,single]
  · simp only [one,fn,apply_bind,eval0,eval,push,num,ix,pair_eq,kt,single]; rfl

end Tronci.Machine.Tree
