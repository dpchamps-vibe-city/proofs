import Submission.Replay

/-! Label the stack from the current supply and remember the next fresh
label in every returned suspension. The right field runs a closure with
F for the observer (a drain), the left quotes it if it is closed. -/
noncomputable section
namespace Tronci.Machine.Replay
open Term Queries Twice Expr Window Guards

-- Even labels for live slots, odd labels for the unused infinite tail.
def supply (n : Nat) := name (2*n)
def inc := fn 1 (val cell ◇ val (v T) ◇ (val cell ◇ val (v T) ◇ arg 0))
theorem inc_eq (n) : inc ⊙ supply n = supply (n+1) := by
  simp only [inc,fn,apply_bind,eval0,eval,push,supply,Nat.mul_succ]; rfl

def stamp := fn 2 (val pack ◇ arg 1 ◇ arg 0 ◇ val (v I))
theorem stamp_eq (k : Nat) (a : V) : stamp ⊙ supply k ⊙ a = tagOf (2*k) a := by
  simp only [stamp,fn,apply_bind,eval0,eval,push,tagOf,supply]

def label : Nat → List V → List V
  | _,[] => []
  | k,a::s => tagOf (2*k) a :: label (k+1) s

def feedMore := fn 6 (arg 5 ◇ (val inc ◇ arg 4) ◇
  (arg 3 ◇ (arg 2 ◇ (val stamp ◇ arg 4 ◇ arg 1))) ◇ arg 2 ◇ arg 0)
def feedLoop := fn 5 (arg 0 ◇ arg 2 ◇ (val feedMore ◇ arg 4 ◇ arg 3 ◇ arg 2 ◇ arg 1))
def applyStack := fix feedLoop

theorem applyStack_eq (k : Nat) (x f : V) (s : List V) :
    applyStack ⊙ supply k ⊙ x ⊙ f ⊙ stack s = spine x ((label k s).map (f ⊙ ·)) := by
  have step (b y z) : applyStack ⊙ b ⊙ y ⊙ f ⊙ z =
      z ⊙ y ⊙ (feedMore ⊙ applyStack ⊙ b ⊙ y ⊙ f) := by
    conv => lhs; unfold applyStack; rw [fix_eq]
    simp only [applyStack,feedLoop,fn,apply_bind,eval0,eval,push]
  induction s generalizing k x with
  | nil => rw [step,empty]; rfl
  | cons a s ih =>
    rw [step,more]
    simp only [feedMore,fn,apply_bind,eval0,eval,push,inc_eq,stamp_eq,ih]; rfl

def freshMore := fn 4 (arg 3 ◇ (val inc ◇ arg 2) ◇ arg 0)
def freshLoop := fn 3 (arg 0 ◇ arg 1 ◇ (val freshMore ◇ arg 2 ◇ arg 1))
def fresh := fix freshLoop

theorem fresh_eq (k : Nat) (s : List V) : fresh ⊙ supply k ⊙ stack s = supply (k+s.length) := by
  have step (b z) : fresh ⊙ b ⊙ z = z ⊙ b ⊙ (freshMore ⊙ fresh ⊙ b) := by
    conv => lhs; unfold fresh; rw [fix_eq]
    simp only [fresh,freshLoop,fn,apply_bind,eval0,eval,push]
  induction s generalizing k with
  | nil => rw [step,empty]; rfl
  | cons a s ih =>
    rw [step,more]
    simp only [freshMore,fn,apply_bind,eval0,eval,push,inc_eq,ih,List.length_cons]
    congr 1; omega

def query := fn 4 (val applyStack ◇ arg 3 ◇ (arg 2 ◇ arg 0) ◇ arg 0 ◇ arg 1)
def exec := fn 4 (val drive ◇ (arg 3 ◇ (val fresh ◇ arg 2 ◇ arg 0)) ◇
   (val query ◇ arg 2 ◇ arg 1 ◇ arg 0))
def proxyBody := fn 3 (val pack ◇ (arg 0 ◇ (val get ◇ val left)) ◇
  (arg 0 ◇ (val get ◇ val right)) ◇ (val exec ◇ arg 2 ◇ arg 1 ◇ arg 0))
def proxy := fix proxyBody

theorem proxy_eq (b H : V) : proxy ⊙ b ⊙ H = pack ⊙ (H ⊙ (get ⊙ left)) ⊙
    (H ⊙ (get ⊙ right)) ⊙ (exec ⊙ proxy ⊙ b ⊙ H) := by
  conv => lhs; unfold proxy; rw [fix_eq]
  simp only [proxy,proxyBody,fn,apply_bind,eval0,eval,push]

theorem query_eq (k : Nat) (H f : V) (s : List V) :
    query ⊙ supply k ⊙ H ⊙ stack s ⊙ f = spine (H ⊙ f) ((label k s).map (f ⊙ ·)) := by
  simp only [query,fn,apply_bind,eval0,eval,push,applyStack_eq]

theorem execute_eq (k : Nat) (H : V) (s : List V) :
    proxy ⊙ supply k ⊙ H ⊙ code ⊙ stack s = drive ⊙ (proxy ⊙ supply (k+s.length)) ⊙
      (query ⊙ supply k ⊙ H ⊙ stack s) := by
  rw [proxy_eq,sim]; simp only [exec,fn,apply_bind,eval0,eval,push,fresh_eq]

-- Trusted code needs both projections. Quote and copy are existing
-- object-level programs, not operations of the metatheory.
def source : Term → Expr
  | var i => arg i
  | app t u => val pack ◇ Quote.quoteAt 0 (t ⬝ u) ◇ copy R (t ⬝ u) ◇
    (val pushArg ◇ source t ◇ source u)
  | lam t => val pack ◇ Quote.quoteAt 0 (lam t) ◇ copy R (lam t) ◇
    (val popArg ◇ (source t).abs)

def src (t : Term) (ρ : Nat → V) := (source t).eval ρ

theorem src_quote (t : Term) (σ : Nat → Term) (ρ : Nat → V)
    (env : ∀ i, (σ i).Closed → ρ i ⊙ left = Quote.text (σ i))
    (h : (t.subst σ).Closed) : src t ρ ⊙ left = Quote.text (t.subst σ) := by
  have key : (Quote.quoteAt 0 t).eval ρ = Quote.text (t.subst σ) := Quote.quote_eq t σ ρ env 0 h
  cases t with
  | var i => exact env _ h
  | lam | app => simp only [src,source,eval,fst,key]

theorem src_base (t : Term) (σ : Nat → Term) (ρ : Nat → V)
    (env : ∀ i, ρ i ⊙ right = base (σ i)) : src t ρ ⊙ right = base (t.subst σ) := by
  have eq : src t ρ ⊙ right = clos t ρ ⊙ right := by
    cases t <;> simp only [src,source,clos,compile,eval,snd]
  rw [eq,runtime _ _ (.inr rfl),base,inst,subst_subst]
  exact sub_eq _ _ _ (fun i => (env i).symm)

theorem src_app (t u : Term) (ρ : Nat → V) (s : List V) :
    src (t ⬝ u) ρ ⊙ code ⊙ stack s = src t ρ ⊙ code ⊙ stack (src u ρ :: s) := by
  simp only [src,source,eval,sim,pushArg,fn,apply_bind,eval0,push]; rfl

theorem src_lam (t : Term) (ρ : Nat → V) (a : V) (s : List V) :
    src (lam t) ρ ⊙ code ⊙ stack (a::s) = src t (push a ρ) ⊙ code ⊙ stack s := by
  simp only [src,source,eval,sim,popArg,fn,apply_bind,eval0,eval_abs,push,more,popCont]

-- A raw node may have any number of binders, and all *other* slots
-- may occur with arbitrary multiplicity under the head.
inductive FreeHead : Term → Prop
  | lam {t} : FreeHead t → FreeHead (Term.lam t)
  | node (i : Nat) (l : List Term) : (∀ t ∈ l, FreeHead t) →
      (∀ t ∈ l, t.Fresh i) → FreeHead (apps (var i) l)

def halt := pack ⊙ v I ⊙ v F ⊙ (fn 1 (arg 0 ◇ val (v F) ◇ val (fn 2 (arg 1 ◇ val left))))
def endPt : Slot := ⟨var 0, halt⟩
def known (e : Nat → Slot) (t : Term) := (⟨t.subst (syn e), src t (sem e)⟩ : Slot)
def suspend (k : Nat) (x : Term) (H : V) := (⟨x,proxy ⊙ supply k ⊙ H⟩ : Slot)

def points (e : Nat → Slot) (b : Nat → Nat) (f : V) := fun i => f ⊙ tagOf (b i) (e i).a
def view (e : Nat → Slot) (b : Nat → Nat) (t : Term) (f : V) := sub t (points e b f)

theorem view_base {e : Nat → Slot} (baseEq : ∀ i, (e i).a ⊙ right = base (e i).x)
    (b : Nat → Nat) (t : Term) : view e b t (get ⊙ right) = base (paint 1 (syn e) t) := by
  have c := veq.mpr (cv_sub (paint_conv t 1 (syn e)) (single F))
  rw [subst_subst] at c
  apply Eq.trans _ c.symm
  apply sub_eq; intro i
  simp only [points,get_eq,baseEq]; rfl

/-- Freshness is needed only for equality of two instantiations. -/
theorem sub_congr (t : Term) (ρ σ : Nat → V)
    (h : ∀ j, ¬ t.Fresh j → ρ j = σ j) : sub t ρ = sub t σ := by
  have same (u : Term) (a c : Nat → Term) (e : ∀ j, ¬u.Fresh j → a j = c j) :
      u.subst a = u.subst c := by
    induction u generalizing a c with
    | var i => exact e i (by simp [Fresh])
    | app t v ih ik =>
      exact congrArg₂ app (ih _ _ (fun j hj => e j (fun h => hj h.1)))
        (ik _ _ (fun j hj => e j (fun h => hj h.2)))
    | lam t ih =>
      apply congrArg lam; apply ih
      rintro (_|j) hj
      · rfl
      · rw [up,up,e j hj]
  unfold sub; rw [same t _ (fun j => raw (σ j)) (fun j hj => congrArg raw (h j hj))]

end Tronci.Machine.Replay
