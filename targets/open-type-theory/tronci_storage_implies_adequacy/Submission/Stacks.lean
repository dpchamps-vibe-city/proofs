import Submission.Algebra

/-! Encoded stacks of paired closures, carrying a left and a right runtime
projection as well as a simulated computation. -/
noncomputable section
namespace Tronci.Machine
open Term Queries Twice Expr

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

def walkStep := fn 5 (arg 4 ◇ arg 3 ◇ (arg 2 ◇ (arg 1 ◇ arg 3)) ◇ arg 0)
-- walk project start stack = foldl (λt x.t (x project)) start stack
def walkBody := fn 4 (arg 0 ◇ arg 1 ◇ (val walkStep ◇ arg 3 ◇ arg 2 ◇ arg 1))
def walk := fix walkBody

theorem walk_eq (p x : V) (l : List V) : walk ⊙ p ⊙ x ⊙ stack l = spine x (l.map (· ⊙ p)) := by
  have recu (y z) : walk ⊙ p ⊙ y ⊙ z = z ⊙ y ⊙ (walkStep ⊙ walk ⊙ p ⊙ y) := by
    conv => lhs; unfold walk; rw [fix_eq]
    simp only [walkBody,walk,fn,apply_bind,eval0,eval,push]
  induction l generalizing x with
  | nil => rw [recu,empty]; rfl
  | cons a l ih =>
    rw [recu,more]
    simp only [walkStep,fn,apply_bind,eval0,eval,push,ih]; rfl

/-- Add the pending stack after the arguments emitted by a producer. -/
def extend := fn 4 (val walk ◇ arg 3 ◇ (arg 2 ◇ arg 0) ◇ arg 1)

theorem extend_eq (p d : V) (l : List V) (x : V) :
    extend ⊙ p ⊙ d ⊙ stack l ⊙ x = spine (d ⊙ x) (l.map (· ⊙ p)) := by
  simp only [extend,fn,apply_bind,eval0,eval,push,walk_eq]

/-- The initial gather program skips the already known number of slots. -/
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

/-- A curried constructor for raw children, once their number is known. -/
-- The tail here must delay putting the new head on the stack until all
-- remaining arguments have arrived. Accumulate a difference list instead.
def snoc := fn 3 (arg 2 ◇ (val cell ◇ arg 1 ◇ arg 0))
def endList := fn 1 (arg 0 ◇ val (v T))
def readStep := fn 3 (arg 2 ◇ (val snoc ◇ arg 1 ◇ arg 0))
def readN : Nat → V
  | 0 => endList
  | k+1 => readStep ⊙ readN k

theorem take_stack (l : List V) (a : V) (s : List V)
    (ha : ∀ t, a ⊙ stack t = stack (s ++ t)) :
    spine (readN l.length ⊙ a) l = stack (s ++ l) := by
  induction l generalizing s a with
  | nil =>
    rw [snil,List.length_nil,readN]
    simp only [endList,fn,apply_bind,eval0,eval,push]
    exact ha []
  | cons x l ih =>
    rw [scons,List.length_cons,readN]
    simp only [readStep,fn,apply_bind,eval0,eval,push]
    rw [ih _ (s ++ [x])]
    · simp
    · intro t
      simp only [snoc,fn,apply_bind,eval0,eval,push]
      rw [List.append_assoc,List.singleton_append]; exact ha (x::t)

theorem read_eq (l : List V) : spine (readN l.length ⊙ v I) l = stack l :=
  take_stack l _ [] (fun _ => it _)

/-- Zip two lists of children into paired closures above a given tail. -/
def pairStep := fn 7 (val cell ◇ (arg 5 ◇ arg 3 ◇ arg 1) ◇
  (arg 6 ◇ arg 5 ◇ arg 4 ◇ arg 2 ◇ arg 0))
def pairCont := fn 6 (arg 3 ◇ val (v F) ◇ (val pairStep ◇ arg 5 ◇ arg 4 ◇ arg 2 ◇ arg 1 ◇ arg 0))
def pairBody := fn 5 (arg 1 ◇ arg 2 ◇ (val pairCont ◇ arg 4 ◇ arg 3 ◇ arg 0 ◇ arg 2))
def pairUp := fix pairBody

theorem pair_eq (f : V) (tail l r : List V) (len : l.length = r.length) :
    pairUp ⊙ f ⊙ stack tail ⊙ stack l ⊙ stack r =
      stack ((List.zipWith (fun x y => f ⊙ x ⊙ y) l r) ++ tail) := by
  have next (x y) : pairUp ⊙ f ⊙ stack tail ⊙ x ⊙ y =
      x ⊙ stack tail ⊙ (pairCont ⊙ pairUp ⊙ f ⊙ y ⊙ stack tail) := by
    conv => lhs; unfold pairUp; rw [fix_eq]
    simp only [pairBody,pairUp,fn,apply_bind,eval0,eval,push]
  induction l generalizing r with
  | nil => rw [next,empty]; rfl
  | cons x l ih =>
    cases r with
    | nil => contradiction
    | cons y r =>
      rw [next,more]
      simp only [pairCont,fn,apply_bind,eval0,eval,push,more,pairStep,ih _ (Nat.succ.inj len)]
      rfl
end Tronci.Machine
