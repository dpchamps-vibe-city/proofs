import Submission.KPartial

/-!
Normalize a partial tree by weak-head evaluation and recursion under exposed
constructors. Whole-tree comparisons (even to test stability) are unsafe:
an erased argument may contain *no usable code at all*.
-/
noncomputable section
namespace Tronci.Machine.KRead
open Term Expr Quote Tree Queries Relation

-- On a neutral head extend the spine without looking at the operand.
def fire := fn 3 (arg 2 ◇ (val replace ◇ arg 0 ◇ (val one ◇ arg 1)))
def attach := fn 3 (val casesOnTree ◇ arg 1 ◇
  (val (v T) ◇ (val mkApp ◇ arg 1 ◇ arg 0)) ◇ (val fire ◇ arg 2 ◇ arg 0) ◇
  (val (v T) ◇ (val (v T) ◇ (val mkApp ◇ arg 1 ◇ arg 0))))
def descend := fn 3 (val attach ◇ arg 2 ◇ (arg 2 ◇ arg 1) ◇ arg 0)
def head := fix (fn 2 (val casesOnTree ◇ arg 0 ◇ val mkVar ◇ val mkLam ◇ (val descend ◇ arg 1)))

theorem unfold_head (x : V) : head ⊙ x = casesOnTree ⊙ x ⊙ mkVar ⊙ mkLam ⊙ (descend ⊙ head) := by
  conv => lhs; unfold head; rw [fix_eq]
  simp only [head,fn,apply_bind,eval0,eval,push]

theorem head_app (x y : V) : head ⊙ (mkApp ⊙ x ⊙ y) = attach ⊙ head ⊙ (head ⊙ x) ⊙ y := by
  rw [unfold_head,casesA]
  simp only [descend,fn,apply_bind,eval0,eval,push]

theorem head_beta (x y : V) : head ⊙ (mkApp ⊙ (mkLam ⊙ x) ⊙ y) =
    head ⊙ (replace ⊙ x ⊙ (one ⊙ y)) := by
  rw [head_app,unfold_head,casesL]
  simp only [attach,fn,apply_bind,eval0,eval,push,casesL,fire]

theorem head_step {n s t x} (h : Part n s x) (e : SpineStep s t) :
    ∃ y, Part n t y ∧ head ⊙ x = head ⊙ y := by
  induction e generalizing n x with
  | root =>
    cases h with | app a b => cases a with | lam g => exact ⟨_,g.beta b,head_beta _ _⟩
  | app _ _ ih =>
    cases h with | app a b =>
      obtain ⟨_,k,m⟩ := ih a
      exact ⟨_,.app k b,by rw [head_app,head_app,m]⟩

theorem head_steps {n s t x} (h : Part n s x) (e : Steps s t) :
    ∃ y, Part n t y ∧ head ⊙ x = head ⊙ y := by
  induction e with
  | refl => exact ⟨_,h,rfl⟩
  | tail _ s ih =>
    obtain ⟨_,g,k⟩ := ih
    obtain ⟨_,f,m⟩ := head_step g s
    exact ⟨_,f,k.trans m⟩

-- Recursing on the left of a neutral application, we already have a
-- weak-head result. Only bodies and operands need a new head computation.
def body := fn 2 (val mkLam ◇ (arg 1 ◇ (val head ◇ arg 0)))
def spineNode := fn 3 (val mkApp ◇ (arg 2 ◇ arg 1) ◇ (arg 2 ◇ (val head ◇ arg 0)))
def deep := fix (fn 2 (val casesOnTree ◇ arg 0 ◇ val mkVar ◇ (val body ◇ arg 1) ◇
  (val spineNode ◇ arg 1)))

theorem unfold_deep (x : V) : deep ⊙ x = casesOnTree ⊙ x ⊙ mkVar ⊙ (body ⊙ deep) ⊙
    (spineNode ⊙ deep) := by
  conv => lhs; unfold deep; rw [fix_eq]
  simp only [deep,fn,apply_bind,eval0,eval,push]

def Neutral (x : V) := ∀ y, attach ⊙ head ⊙ x ⊙ y = mkApp ⊙ x ⊙ y

theorem normalize_aux {s t : Term} (r : StdRed s t) (nt : t.Normal) {n x}
    (c : small n t) (h : Part n s x) : deep ⊙ (head ⊙ x) = text t ∧
    ((∀ a, t ≠ lam a) → Neutral (head ⊙ x)) := by
  induction r generalizing n x with
  | @var s i e =>
    obtain ⟨y,g,hx⟩ := head_steps h e
    have lt : i < n := Nat.lt_of_not_ge fun k => c (i-n) (by omega)
    cases g with
    | hole => omega
    | var =>
      rw [hx,unfold_head,cases_var,var_eq]
      constructor
      · rw [unfold_deep,cases_var,var_eq]
      · intro _ y; simp only [attach,fn,apply_bind,eval0,eval,push,cases_var,kt]
  | lam e _ ih =>
    obtain ⟨_,g,hx⟩ := head_steps h e
    cases g with | lam k =>
      have out := (ih (fun _ a => nt _ (.lam a)) (n := n+1) (fun i => c i) k).1
      refine ⟨?_,fun a => (a _ rfl).elim⟩
      rw [hx,unfold_head,casesL,unfold_deep,casesL]
      simp only [body,fn,apply_bind,eval0,eval,push,out,lam_eq]
  | app e _ _ ih ik =>
    obtain ⟨_,g,hx⟩ := head_steps h e
    cases g with | app a b =>
      obtain ⟨l,z⟩ := ih (fun _ k => nt _ (.appL _ k)) (fun i => (c i).1) a
      have r := (ik (fun _ k => nt _ (.appR _ k)) (fun i => (c i).2) b).1
      have neutral := z (by rintro _ eq; rw [eq] at nt; exact nt _ (.root _ _))
      rw [hx,head_app,neutral]
      constructor
      · rw [unfold_deep,casesA]
        simp only [spineNode,fn,apply_bind,eval0,eval,push,l,r,app_eq]
      · intro _ y; simp only [attach,fn,apply_bind,eval0,eval,push,casesA,kt]

theorem normalize {s t : Term} (e : Conv s t) (nt : t.Normal) (ct : t.Closed) {x}
    (h : Part 0 s x) : deep ⊙ (head ⊙ x) = text t :=
  (normalize_aux (StdRed.of_conv e nt) nt (n := 0) ct h).1

end Tronci.Machine.KRead
