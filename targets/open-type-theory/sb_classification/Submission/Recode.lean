import Support.TronciQuote
import Submission.Tree

/-!
# Re-encode the reader's tree in the specified Church representation

The equality required here is beta alone. We construct the three literal
lambdas and prove conversion under them, not merely agreement on arguments.
-/
noncomputable section
namespace Tronci.Machine.Tree
open Term Expr Quote

def indexStep := fn 3 (val (v churchSucc) ◇ (arg 2 ◇ arg 0))
def indexCode := fix (fn 2 (arg 0 ◇ val (v (church 0)) ◇ (val indexStep ◇ arg 1)))

theorem index_eq (i : Nat) : indexCode ⊙ num i = v (church i) := by
  have step (x : V) : indexCode ⊙ x = x ⊙ v (church 0) ⊙ (indexStep ⊙ indexCode) := by
    conv => lhs; unfold indexCode; rw [fix_eq]
    simp only [indexCode,fn,apply_bind,eval0,eval,push]
  induction i with
  | zero => rw [step]; exact nil_eq _ _
  | succ i ih =>
    rw [step,num,ix,pair_eq]
    change indexStep ⊙ indexCode ⊙ bits Word.nil ⊙ num i = _
    simp only [indexStep,fn,apply_bind,eval0,eval,push,ih]
    exact veq.mpr (church_successor.2 i)

/-- Unfold a child under exactly the handlers of its parent. -/
def unpack (x : Term) := x ⬝ var 2 ⬝ var 1 ⬝ var 0

theorem unpack_eq (t : Term) : Conv (unpack (syntaxCode t)) (codeBody t) := by
  apply veq.mp
  unfold unpack
  simp only [vapp]
  rw [← sclosed (syntaxCode_closed t) (fun _ => v I)]
  simp only [syntaxCode,slam]
  induction t with
  | var i => simp only [codeBody,sapp,svar,push,sclosed (church_closed i),vapp]
  | lam t ih => simp only [codeBody,sapp,svar,push,ih,vapp]
  | app s t ih ik => simp only [codeBody,sapp,svar,push,ih,ik,vapp]

def makeV := lam (lam (lam (lam (var 2 ⬝ var 3))))
def makeL := lam (lam (lam (lam (var 0 ⬝ unpack (var 3)))))
def makeA := lam (lam (lam (lam (lam (var 1 ⬝ unpack (var 4) ⬝ unpack (var 3))))))

theorem under₃ {x y : Term} (h : Conv x y) :
    Conv (lam (lam (lam x))) (lam (lam (lam y))) :=
  h.map (fun t => lam (lam (lam t))) (fun e => .lam (.lam (.lam e)))

theorem makeV_eq (i : Nat) : v makeV ⊙ v (church i) = v (syntaxCode (var i)) := by
  apply veq.mpr
  have h := (Beta.root (lam (lam (lam (var 2 ⬝ var 3)))) (church i)).conv
  simp only [inst,Term.subst,up,single,(church_closed i).rename] at h
  exact h

theorem makeL_eq (t : Term) : v makeL ⊙ v (syntaxCode t) = v (syntaxCode (lam t)) := by
  apply veq.mpr
  have h := (Beta.root (lam (lam (lam (var 0 ⬝ unpack (var 3))))) (syntaxCode t)).conv
  simp only [inst,unpack,Term.subst,up,single,(syntaxCode_closed t).rename] at h
  exact h.trans (under₃ (r (var 0) (unpack_eq t)))

theorem makeA_eq (s t : Term) :
    v makeA ⊙ v (syntaxCode s) ⊙ v (syntaxCode t) = v (syntaxCode (s ⬝ t)) := by
  apply veq.mpr
  have h := (Beta.root (lam (lam (lam (lam (var 1 ⬝ unpack (var 4) ⬝ unpack (var 3))))))
    (syntaxCode s)).conv
  simp only [inst,unpack,Term.subst,up,single,(syntaxCode_closed s).rename] at h
  have k := (Beta.root (lam (lam (lam (var 1 ⬝ unpack (syntaxCode s) ⬝ unpack (var 3)))))
    (syntaxCode t)).conv
  simp only [inst,unpack,Term.subst,up,single,(syntaxCode_closed s).subst,
    (syntaxCode_closed t).rename] at k
  exact ((l h _).trans k).trans (under₃ (both (r (var 1) (unpack_eq s)) (unpack_eq t)))

def recode := fold (fn 1 (val (v makeV) ◇ (val indexCode ◇ arg 0))) (v makeL) (v makeA)

theorem recode_eq (t : Term) : recode ⊙ text t = v (syntaxCode t) := by
  unfold recode
  induction t with
  | var i => simp only [fold_var,fn,apply_bind,eval0,eval,push,index_eq,makeV_eq]
  | lam t ih => rw [fold_lam,ih,makeL_eq]
  | app s t ih ik => rw [fold_app,ih,ik,makeA_eq]

end Tronci.Machine.Tree
