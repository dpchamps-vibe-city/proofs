import Submission.Tree

/-!
# Normalizing the stored syntax

Iterate Takahashi's complete development until the code is unchanged. We
only need correctness on inputs with a normal form. In particular, we do
not infer normality from stability on arbitrary terms (consider Ω).
-/
noncomputable section
namespace Tronci.Machine.Tree
open Term Expr Quote

/-- In the redex branch the arguments are the recursive program, operand
and body. Develop *both* before substituting. -/
def redex := fn 3 (val replace ◇ (arg 2 ◇ arg 0) ◇ (val one ◇ (arg 2 ◇ arg 1)))
def plain := fn 3 (val mkApp ◇ (arg 2 ◇ arg 1) ◇ (arg 2 ◇ arg 0))

/-- Test the operator's *original* constructor, not the developed one. -/
def devApp := fn 3 (val casesOnTree ◇ arg 1 ◇
  (val (v T) ◇ (val plain ◇ arg 2 ◇ arg 1 ◇ arg 0)) ◇
  (val redex ◇ arg 2 ◇ arg 0) ◇
  (val (v T) ◇ (val (v T) ◇ (val plain ◇ arg 2 ◇ arg 1 ◇ arg 0))))

def dev := fix (fn 2 (val casesOnTree ◇ arg 0 ◇ val mkVar ◇
  (val unaryRec ◇ val mkLam ◇ arg 1) ◇ (val devApp ◇ arg 1)))

theorem dev_unfold (x : V) : dev ⊙ x = casesOnTree ⊙ x ⊙ mkVar ⊙
    (unaryRec ⊙ mkLam ⊙ dev) ⊙ (devApp ⊙ dev) := by
  conv => lhs; unfold dev; rw [fix_eq]
  simp only [dev,fn,apply_bind,eval0,eval,push]

theorem dev_eq (t : Term) : dev ⊙ text t = text t.develop := by
  induction t using Term.develop.induct with
  | case1 i => rw [dev_unfold,cases_var,var_eq]; rfl
  | case2 t ih =>
    rw [dev_unfold,cases_lam]
    simp only [unaryRec,fn,apply_bind,eval0,eval,push,ih,lam_eq,develop]
  | case3 x y ih ik =>
    rw [dev_unfold,cases_app]
    simp only [devApp,redex,fn,apply_bind,eval0,eval,push,cases_lam,ih,ik,contract,develop]
  | case4 x y notLam ih ik =>
    rw [dev_unfold,cases_app]
    cases x with
    | lam _ => exact (notLam _ rfl).elim
    | var | app =>
      simp only [devApp,plain,fn,apply_bind,eval0,eval,push,cases_var,cases_app,kt,
        ih,ik,app_eq,develop]

/-- A finite chain of complete developments ending at the specified tree. -/
inductive Reaches : Term → Term → Prop
  | done (t : Term) : Reaches t t
  | more {t n : Term} : Reaches t.develop n → Reaches t n

theorem parallel_normal {n t : Term} (hn : n.Normal) (h : Parallel n t) : t = n :=
  (Relation.reflTransGen_iff_eq hn).mp h.steps

/-- Pull a terminating development chain back across a parallel step.
The triangle lemma twice gives `t* ⇒ u*` from `t ⇒ u`. -/
theorem Reaches.back {t u n : Term} (h : Reaches u n) (hn : n.Normal) (e : Parallel t u) :
    Reaches t n := by
  induction h generalizing t with
  | done n =>
    apply Reaches.more
    rw [parallel_normal hn e.triangle]
    exact .done _
  | more _ ih => exact .more (ih hn e.triangle.triangle)

theorem reaches_normal {t n : Term} (h : Conv t n) (hn : n.Normal) : Reaches t n := by
  obtain ⟨u, ht, hu⟩ := h.join
  have eq := (Relation.reflTransGen_iff_eq hn).mp hu
  subst u
  clear h hu
  induction ht using Relation.ReflTransGen.head_induction_on with
  | refl => exact .done _
  | head e _ ih => exact ih.back hn e.parallel

def normalize := fix (fn 2 (val Quote.eq ◇ arg 0 ◇ (val dev ◇ arg 0) ◇ arg 0 ◇
  (arg 1 ◇ (val dev ◇ arg 0))))

theorem normalize_unfold (t : Term) : normalize ⊙ text t =
    (if t = t.develop then v T else v F) ⊙ text t ⊙ (normalize ⊙ text t.develop) := by
  conv => lhs; unfold normalize; rw [fix_eq]
  simp only [normalize,fn,apply_bind,eval0,eval,push,dev_eq]
  simp only [text,equal,lit_inj.eq_iff]

theorem normalize_eq {t n : Term} (h : Conv t n) (hn : n.Normal) :
    normalize ⊙ text t = text n := by
  have path := reaches_normal h hn
  clear h
  induction path with
  | done n =>
    have stable : n.develop = n := parallel_normal hn (Parallel.refl n).triangle
    rw [normalize_unfold,ite_eq_left stable.symm,kt]
  | @more t n _ ih =>
    by_cases e : t = t.develop
    · exact (congrArg (fun x => normalize ⊙ text x) e).trans (ih hn)
    · rw [normalize_unfold,ite_eq_right e,kf,ih hn]

end Tronci.Machine.Tree
