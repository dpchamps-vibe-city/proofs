import Submission.Compile

/-! Code for quoting the closed part of a program closure. These quotation
operations are only applied to *trusted* syntax (the given program). The
result need not be meaningful when a closure contains the open data tag. -/
noncomputable section
namespace Tronci.Machine.Quote
open Term Queries Twice Expr

inductive Word
  | nil
  | pair (l r : Word)
  deriving DecidableEq

open Word

def bits : Word → V
  | nil => v T
  | pair a b => cell ⊙ bits a ⊙ bits b

theorem nil_eq (x y) : bits nil ⊙ x ⊙ y = x := kt _ _
theorem pair_eq (a b x y) : bits (pair a b) ⊙ x ⊙ y = y ⊙ bits a ⊙ bits b := by
  simp only [bits,cell,fn,apply_bind,eval0,eval,push]

def yesNo := fn 2 (val (v F))
def double := fn 5 (arg 4 ◇ arg 3 ◇ arg 1 ◇ (arg 4 ◇ arg 2 ◇ arg 0) ◇ val (v F))
def branch := fn 4 (arg 2 ◇ val (v F) ◇ (val double ◇ arg 3 ◇ arg 1 ◇ arg 0))
def compareBody := fn 3 (arg 1 ◇ (arg 0 ◇ val (v T) ◇ val yesNo) ◇
  (val branch ◇ arg 2 ◇ arg 0))
def eq := fix compareBody

theorem equal (x y : Word) : eq ⊙ bits x ⊙ bits y = if x = y then v T else v F := by
  have un (a b) : eq ⊙ a ⊙ b = a ⊙ (b ⊙ v T ⊙ yesNo) ⊙ (branch ⊙ eq ⊙ b) := by
    conv => lhs; unfold eq; rw [fix_eq]
    simp only [compareBody,eq,fn,apply_bind,eval0,eval,push]
  induction x generalizing y with
  | nil => cases y <;> rw [un] <;> simp [nil_eq,pair_eq,yesNo,fn,apply_bind,eval0,eval]
  | pair a b ia ib =>
    cases y with
    | nil => rw [un,pair_eq]; simp [branch,fn,apply_bind,eval0,eval,push,nil_eq]
    | pair c d =>
      rw [un,pair_eq]
      simp only [branch,fn,apply_bind,eval0,eval,push,pair_eq,double,ia,ib,Word.pair.injEq]
      by_cases h : a = c <;> simp [h]

def ix : Nat → Word
  | 0 => nil
  | i+1 => pair nil (ix i)

def lit : Term → Word
  | var i => pair nil (ix i)
  | lam t => pair (ix 1) (lit t)
  | app t u => pair (ix 2) (pair (lit t) (lit u))

theorem ix_inj : Function.Injective ix := by
  intro m
  induction m with
  | zero => intro n; cases n <;> simp [ix]
  | succ m ih =>
    intro n; cases n with
    | zero => simp [ix]
    | succ n => exact fun e => congrArg _ (ih (Word.pair.inj e).2)

theorem lit_inj : Function.Injective lit := by
  intro x
  induction x with
  | var i =>
    intro y; cases y with
    | var j => exact fun e => congrArg _ (ix_inj (Word.pair.inj e).2)
    | lam | app => simp [lit,ix]
  | lam x ih =>
    intro y; cases y with
    | lam y => exact fun e => congrArg _ (ih (Word.pair.inj e).2)
    | var | app => simp [lit,ix]
  | app x y ih ik =>
    intro z; cases z with
    | app u v =>
      intro e; obtain ⟨a,b⟩ := Word.pair.inj (Word.pair.inj e).2
      exact congrArg₂ app (ih a) (ik b)
    | var | lam => simp [lit,ix]

def text (t : Term) := bits (lit t)

def quoteAt (n : Nat) : Term → Expr
  | var i => if i < n then val (text (var i)) else arg (i-n) ◇ val left
  | lam t => val cell ◇ val (bits (ix 1)) ◇ quoteAt (n+1) t
  | app t u => val cell ◇ val (bits (ix 2)) ◇ (val cell ◇ quoteAt n t ◇ quoteAt n u)

def ups (σ : Nat → Term) : Nat → Nat → Term
  | 0 => σ
  | n+1 => up (ups σ n)

def small (n : Nat) (t : Term) := ∀ i, t.Fresh (i+n)

theorem bound (σ : Nat → Term) (n i : Nat) (h : i < n) : ups σ n i = var i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => rw [ups,up,ih i (by omega)]; rfl

theorem free (σ : Nat → Term) (n i : Nat) (h : small n (ups σ n (i+n))) :
    (σ i).Closed ∧ ups σ n (i+n) = σ i := by
  induction n with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    have back : small n (ups σ n (i+n)) := by
      intro j
      have u := h j
      rw [ups,Nat.add_succ,up,Nat.add_succ] at u
      suffices ∀ (t : Term) (r : Nat → Nat) k, (t.rename r).Fresh (r k) → t.Fresh k from
        this _ Nat.succ _ u
      intro t; induction t with
      | var => exact fun _ _ a b => a (congrArg _ b)
      | app _ _ a b => exact fun _ _ e => ⟨a _ _ e.1,b _ _ e.2⟩
      | lam _ a => exact fun r k e => a (upRen r) (k+1) e
    obtain ⟨c,e⟩ := ih back
    exact ⟨c,by rw [ups,Nat.add_succ,up,e,c.rename]⟩

theorem quote_eq (t : Term) (σ : Nat → Term) (ρ : Nat → V)
    (env : ∀ i, (σ i).Closed → ρ i ⊙ left = text (σ i))
    (n : Nat) (h : small n (t.subst (ups σ n))) :
    (quoteAt n t).eval ρ = text (t.subst (ups σ n)) := by
  induction t generalizing n with
  | var i =>
    rw [quoteAt,Term.subst]
    by_cases lt : i < n
    · rw [ite_eq_left lt,bound _ _ _ lt]; rfl
    · obtain ⟨j,rfl⟩ : ∃ j, i = j+n := ⟨i-n,by omega⟩
      obtain ⟨c,e⟩ := free σ n j h
      rw [ite_eq_right lt,e,Nat.add_sub_cancel]; exact env j c
  | lam t ih =>
    have k := ih (n+1) (fun i => h i)
    simp only [quoteAt,eval,k]; rfl
  | app t u ih ik =>
    have a := ih n (fun i => (h i).1)
    have b := ik n (fun i => (h i).2)
    simp only [quoteAt,eval,a,b]; rfl

end Tronci.Machine.Quote
