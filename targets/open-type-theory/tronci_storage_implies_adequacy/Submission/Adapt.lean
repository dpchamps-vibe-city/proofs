import Submission.Window
import Submission.Quote

/-! Conversion between machine closures and raw callbacks. Only the trusted
program is compiled, never the unknown input. Raw subterms run directly,
with sliding selectors standing for their free variables. -/
noncomputable section
namespace Tronci.Machine.Window
open Term Queries Twice Expr

-- Push all the stack entries onto raw r, each wrapped in a selector.
def feedStep := fn 5 (arg 4 ◇ arg 3 ◇ (arg 2 ◇ (arg 3 ◇ arg 1)) ◇ arg 0)
def feedBody := fn 4 (arg 0 ◇ arg 1 ◇ (val feedStep ◇ arg 3 ◇ arg 2 ◇ arg 1))
def feed := fix feedBody

theorem feed_eq (a r : V) (s : List V) : feed ⊙ a ⊙ r ⊙ stack s = spine r (s.map (a ⊙ ·)) := by
  have step (x y) : feed ⊙ a ⊙ x ⊙ y = y ⊙ x ⊙ (feedStep ⊙ feed ⊙ a ⊙ x) := by
    conv => lhs; unfold feed; rw [fix_eq]
    simp only [feedBody,feed,fn,apply_bind,eval0,eval,push]
  induction s generalizing r with
  | nil => rw [step,empty]; rfl
  | cons x s ih =>
    rw [step,more]; simp only [feedStep,fn,apply_bind,eval0,eval,push,ih]; rfl

def mapStep := fn 4 (val cell ◇ (arg 2 ◇ arg 1) ◇ (arg 3 ◇ arg 2 ◇ arg 0))
def mapBody := fn 3 (arg 0 ◇ val (v T) ◇ (val mapStep ◇ arg 2 ◇ arg 1))
def transform := fix mapBody

theorem transform_eq (f : V) (l : List V) : transform ⊙ f ⊙ stack l = stack (l.map (f ⊙ ·)) := by
  have step (x) : transform ⊙ f ⊙ x = x ⊙ v T ⊙ (mapStep ⊙ transform ⊙ f) := by
    conv => lhs; unfold transform; rw [fix_eq]
    simp only [mapBody,transform,fn,apply_bind,eval0,eval,push]
  induction l with
  | nil => rw [step,empty]; rfl
  | cons x l ih =>
    rw [step,more]; simp only [mapStep,fn,apply_bind,eval0,eval,push,ih]; rfl

-- A raw value is allowed to supply syntax only if it is an alias for a
-- clean machine closure. In that case the selector prefix is empty.
def resume := fn 2 (arg 0 ◇ val left ◇ val code ◇ (val transform ◇ arg 1 ◇ (arg 0 ◇ val right)))
def execute (w : Nat) := fn 3 (val resume ◇ arg 2 ◇
   (val (post (pad w)) ◇ (val feed ◇ val (sel w) ◇ arg 1 ◇ arg 0)))
def adaptBody (w : Nat) := fn 2 (val pack ◇ (val (post (pad w)) ◇ arg 0 ◇ val left ◇ val left) ◇
  val (v I) ◇ (val (execute w) ◇ arg 1 ◇ arg 0))
def adapt (w : Nat) := fix (adaptBody w)

theorem adapt_eq (w : Nat) (r : V) : adapt w ⊙ r = pack ⊙ (post (pad w) ⊙ r ⊙ left ⊙ left)
    ⊙ v I ⊙ (execute w ⊙ adapt w ⊙ r) := by
  conv => lhs; unfold adapt; rw [fix_eq]
  simp only [adapt,adaptBody,fn,apply_bind,eval0,eval,push]

theorem alias_quote (w : Nat) (a : V) : adapt w ⊙ (sel w ⊙ a) ⊙ left = a ⊙ left := by
  have h : spine (sel w ⊙ a) (pad w) = pack ⊙ a ⊙ stack [] ⊙ v I :=
    run w a [] [] (by simp [Ready])
  rw [adapt_eq,fst,post_eq,h,fst]

theorem call {w : Nat} {x a : V} {s rawArgs tail : List V}
    (h : spine x (s.map (sel w ⊙ ·)) = spine (sel w ⊙ a) (rawArgs ++ tail.map (sel w ⊙ ·)))
    (le : Ready w rawArgs) :
    adapt w ⊙ x ⊙ code ⊙ stack s = a ⊙ code ⊙
      stack ((rawArgs ++ tail.map (sel w ⊙ ·)).map (adapt w ⊙ ·)) := by
  rw [adapt_eq,sim]
  simp only [execute,fn,apply_bind,eval0,eval,push,feed_eq,h,post_eq]
  rw [← scat,run w a rawArgs tail le]
  simp only [resume,fn,apply_bind,eval0,eval,push,fst,snd,transform_eq]

-- Only the closed source storage operator is translated by this function.
def program : Term → Expr
  | var i => arg i
  | app t u => val pack ◇ Quote.quoteAt 0 (t ⬝ u) ◇ val (v I) ◇
    (val pushArg ◇ program t ◇ program u)
  | lam t => val pack ◇ Quote.quoteAt 0 (lam t) ◇ val (v I) ◇
    (val popArg ◇ (program t).abs)

def prog (t : Term) (ρ : Nat → V) := (program t).eval ρ

theorem prog_quote (t : Term) (σ : Nat → Term) (ρ : Nat → V)
    (env : ∀ i, (σ i).Closed → ρ i ⊙ left = Quote.text (σ i))
    (h : (t.subst σ).Closed) : prog t ρ ⊙ left = Quote.text (t.subst σ) := by
  have key : (Quote.quoteAt 0 t).eval ρ = Quote.text (t.subst σ) := Quote.quote_eq t σ ρ env 0 h
  cases t with
  | var i => exact env _ h
  | lam | app => simp only [prog,program,eval,fst,key]

theorem prog_app (t u : Term) (ρ : Nat → V) (s : List V) :
    prog (t ⬝ u) ρ ⊙ code ⊙ stack s = prog t ρ ⊙ code ⊙ stack (prog u ρ :: s) := by
  simp only [prog,program,eval,sim,pushArg,fn,apply_bind,eval0,push]; rfl

theorem prog_lam (t : Term) (ρ : Nat → V) (a : V) (s : List V) :
    prog (lam t) ρ ⊙ code ⊙ stack (a::s) = prog t (push a ρ) ⊙ code ⊙ stack s := by
  simp only [prog,program,eval,sim,popArg,fn,apply_bind,eval0,eval_abs,push,more,popCont]

end Tronci.Machine.Window
