import Submission.Oracle

/-! Compile an arbitrary open term to an abstract machine with two native
projections. Each compilation is one lambda term; the environment supplies
closures, not their syntax. This part is independent of the oracle. -/
noncomputable section
namespace Tronci.Machine
open Term Queries Twice Expr

def L := lam (lam (lam (var 2)))
def R := lam (lam (lam (var 1)))

def copy (p t : Term) := rawTerm (t.subst (fun i => var i ⬝ p))

theorem copy_eq (p t : Term) (ρ : Nat → V) (hp : p.Closed) :
    (copy p t).eval ρ = sub t (fun i => ρ i ⊙ v p) := by
  simp only [copy,eval,ssubst,sapp,svar,sclosed hp]

def pushArg := fn 3 (arg 2 ◇ val code ◇ (val cell ◇ arg 1 ◇ arg 0))
def popCont := fn 3 (arg 2 ◇ arg 1 ◇ val code ◇ arg 0)
def popArg := fn 2 (arg 0 ◇ val (v F) ◇ (val popCont ◇ arg 1))

def compile : Term → Expr
  | var i => arg i
  | app t u => val pack ◇ copy L (t ⬝ u) ◇ copy R (t ⬝ u) ◇
      (val pushArg ◇ compile t ◇ compile u)
  | lam t => val pack ◇ copy L (lam t) ◇ copy R (lam t) ◇
      (val popArg ◇ (compile t).abs)

def clos (t : Term) (ρ : Nat → V) := (compile t).eval ρ

@[simp] theorem cvar (i ρ) : clos (var i) ρ = ρ i := rfl

theorem runtime (t : Term) (ρ : Nat → V) {p : V} (h : p = left ∨ p = right) :
    clos t ρ ⊙ p = sub t (fun i => ρ i ⊙ p) := by
  have lc : L.Closed := by simp [L,Closed,Fresh]
  have rc : R.Closed := by simp [R,Closed,Fresh]
  rcases h with rfl|rfl <;> cases t <;>
    simp only [clos,compile,eval, fst,snd,ssubst,sapp,svar,sclosed lc,sclosed rc,copy] <;> rfl

theorem capp (t u : Term) (ρ : Nat → V) (s : List V) :
    clos (t ⬝ u) ρ ⊙ code ⊙ stack s = clos t ρ ⊙ code ⊙ stack (clos u ρ :: s) := by
  simp only [clos,compile,eval,sim,pushArg,fn,apply_bind,eval0,push]
  rfl

theorem clam (t : Term) (ρ : Nat → V) (a : V) (s : List V) :
    clos (lam t) ρ ⊙ code ⊙ stack (a::s) = clos t (push a ρ) ⊙ code ⊙ stack s := by
  simp only [clos,compile,eval,sim,popArg,fn,apply_bind,eval0,push,more,popCont,eval_abs]

/-- Lift substitution through a lambda when the next action is a pop. -/
theorem enter (t : Term) (σ : Nat → Term) (x : Term) :
    (t.subst (up σ)).inst x = t.subst (push x σ) := by
  rw [inst,subst_subst]; congr 1; funext i
  cases i with
  | zero => rfl
  | succ i => exact inst_shift (σ i) x

theorem unpainted (t : Term) {σ ξ : Nat → Term} {j : Nat}
    (e : ∀ i, (σ i).Fresh j → σ i = ξ i) (h : (t.subst σ).Fresh j) :
    t.subst σ = t.subst ξ := by
  induction t generalizing σ ξ j with
  | var i => exact e _ h
  | app t u ih ik => exact congrArg₂ app (ih e h.1) (ik e h.2)
  | lam t ih =>
    apply congrArg lam
    apply ih (σ := up σ) (ξ := up ξ) (j := j+1) _ h
    rintro (_|i) k
    · rfl
    · have back (a : Term) : (a.rename Nat.succ).Fresh (j+1) → a.Fresh j := by
        suffices ∀ (a : Term) n (r : Nat → Nat), (a.rename r).Fresh (r n) → a.Fresh n from this a j Nat.succ
        intro b; induction b with
        | var => exact fun _ _ hk he => hk (congrArg _ he)
        | app _ _ u w => exact fun _ _ hk => ⟨u _ _ hk.1,w _ _ hk.2⟩
        | lam _ u => exact fun n r hk => u (n+1) (upRen r) hk
      rw [up,up,e i (back _ k)]

/-- Apply F at the free observer. This is the projection used to
consume stacks for the two-copy test. -/
def base (x : Term) := v (x.inst F)

theorem drain {x t : Term} {l : List Term} (h : HeadRed (apps x l) (var 0 ⬝ t)) :
    spine (base x) (l.map base) = v I := by
  have e := veq.mpr (h.subst (single F)).conv
  rw [apps_subst,vapps] at e
  refine Eq.trans (b := spine (v (x.subst (single F)))
    ((l.map (Term.subst (single F))).map v)) ?_ (e.trans ?_)
  · rw [List.map_map]; rfl
  · exact veq.mpr (Beta.root (lam (var 0)) _).conv
end Tronci.Machine
