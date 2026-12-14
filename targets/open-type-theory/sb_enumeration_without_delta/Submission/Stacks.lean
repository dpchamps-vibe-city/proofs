import Submission.Algebra

/-! Scott stacks, closure packets and argument gathering. -/
noncomputable section
namespace Tronci.Machine
open Term Expr

def pack := fn 4 (arg 0 ◇ arg 3 ◇ arg 2 ◇ arg 1)
def left := v (lam (lam (lam (var 2))))
def right := v (lam (lam (lam (var 1))))
def code := fn 3 (arg 0)

@[simp] theorem fst (x y z : V) : pack ⊙ x ⊙ y ⊙ z ⊙ left = x := by
  simp only [pack,fn,apply_bind,eval0,eval,push]
  unfold left
  rw [← sclosed (t := lam (lam (lam (var 2)))) (by simp [Closed, Fresh]) (fun _ => x)]
  simp only [slam,svar,push]
@[simp] theorem snd (x y z : V) : pack ⊙ x ⊙ y ⊙ z ⊙ right = y := by
  simp only [pack,fn,apply_bind,eval0,eval,push]
  unfold right
  rw [← sclosed (t := lam (lam (lam (var 1)))) (by simp [Closed, Fresh]) (fun _ => x)]
  simp only [slam,svar,push]
@[simp] theorem sim (x y z : V) : pack ⊙ x ⊙ y ⊙ z ⊙ code = z := by
  simp only [pack,code,fn,apply_bind,eval0,eval,push]

def cell := fn 4 (arg 0 ◇ arg 3 ◇ arg 2)
def stack : List V → V
  | [] => v T
  | a::l => cell ⊙ a ⊙ stack l

@[simp] theorem empty (e c : V) : stack [] ⊙ e ⊙ c = e := kt _ _
@[simp] theorem more (x l e c) : stack (x::l) ⊙ e ⊙ c = c ⊙ x ⊙ stack l := by
  rw [stack]; simp only [cell,fn,apply_bind,eval0,eval,push]

def pushArg := fn 3 (arg 2 ◇ val code ◇ (val cell ◇ arg 1 ◇ arg 0))
def popCont := fn 3 (arg 2 ◇ arg 1 ◇ val code ◇ arg 0)
def popArg := fn 2 (arg 0 ◇ val (v F) ◇ (val popCont ◇ arg 1))

def grow := lam (lam (lam (lam (var 3 ⬝ var 2 ⬝ (var 1 ⬝ var 0)))))

theorem grow_eq (g f a x : V) : v grow ⊙ g ⊙ f ⊙ a ⊙ x = g ⊙ f ⊙ (a ⊙ x) := by
  rw [← sclosed (t := grow) (by simp [grow, Closed, Fresh]) (fun _ => g)]
  simp only [grow,slam,sapp,svar,push]

/-- Collect k applications before calling a continuation. -/
def gather : Nat → Term
  | 0 => I
  | k+1 => grow ⬝ gather k

theorem gather_eq (l : List V) (f a : V) :
    spine (v (gather l.length) ⊙ f ⊙ a) l = f ⊙ spine a l := by
  induction l generalizing a with
  | nil => simp only [List.length_nil,gather,it,snil]
  | cons x l ih => rw [List.length_cons,gather,vapp,scons,grow_eq,ih,scons]

/-- A list of length k yields the gatherer for k+1 slots. -/
def countStep := fn 3 (val (v grow) ◇ (arg 2 ◇ arg 0))
def countBody := fn 2 (arg 0 ◇ val (v (gather 1)) ◇ (val countStep ◇ arg 1))
def count := fix countBody

theorem count_eq (l : List V) : count ⊙ stack l = v (gather (l.length+1)) := by
  have next (x) : count ⊙ x = x ⊙ v (gather 1) ⊙ (countStep ⊙ count) := by
    conv => lhs; unfold count; rw [fix_eq]
    simp only [countBody,count,fn,apply_bind,eval0,eval,push]
  induction l with
  | nil => rw [next,empty]; rfl
  | cons a l ih =>
    rw [next,more]
    simp only [countStep,fn,apply_bind,eval0,eval,push,ih]; rfl

def snoc := fn 3 (arg 2 ◇ (val cell ◇ arg 1 ◇ arg 0))

end Tronci.Machine
