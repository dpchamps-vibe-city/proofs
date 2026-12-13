import Submission.Church
import Submission.Algebra

/-!
# Closed programs for possibly open syntax

A payload is an environment interpreter assembled by application only. No
abstraction over a dynamically computed term is needed during head reduction.
- Variables are lookup programs, starting at `first` and iterating `skip`.
- Application supplies the environment to both children.
- A lambda adds its argument to the environment as the new zeroth entry.
-/
namespace Tronci.Storage
open Term Machine Queries

/-- Substitute for three binders, with outermost argument `x`. -/
def triple (x y z : Term) := push z (args x y)

theorem beta₃ (t x y z : Term) : Steps (lam (lam (lam t)) ⬝ x ⬝ y ⬝ z)
    (t.subst (triple x y z)) := by
  have h := liftL (beta₂ (lam t) x y) z
  rw [Term.subst] at h
  rw [triple, ← enter]
  exact h.tail (.root _ _)

def cons := lam (lam (lam (var 0 ⬝ var 2 ⬝ var 1)))
def first := lam (var 0 ⬝ T)
def skip := lam (lam (var 1 ⬝ (var 0 ⬝ F)))
def applyAt := lam (lam (lam (var 2 ⬝ var 0 ⬝ (var 1 ⬝ var 0))))
def abstractAt := lam (lam (lam (var 2 ⬝ (cons ⬝ var 0 ⬝ var 1))))

theorem cons_closed : cons.Closed := by simp [cons, Closed, Fresh]
theorem first_closed : first.Closed := by simp [first, T, Closed, Fresh]
theorem skip_closed : skip.Closed := by simp [skip, F, Closed, Fresh]
theorem apply_closed : applyAt.Closed := by simp [applyAt, Closed, Fresh]
theorem abstract_closed : abstractAt.Closed := by simp [abstractAt, cons, Closed, Fresh]

def program : Term → Term
  | var i => iter skip first i
  | s ⬝ t => applyAt ⬝ program s ⬝ program t
  | lam t => abstractAt ⬝ program t

theorem program_closed (t : Term) : (program t).Closed := by
  induction t with
  | var i =>
    induction i with
    | zero => exact first_closed
    | succ i ih => exact fun f => ⟨skip_closed f, ih f⟩
  | app _ _ h k => exact fun f => ⟨⟨apply_closed f, h f⟩, k f⟩
  | lam _ h => exact fun f => ⟨abstract_closed f, h f⟩

def lookup (e : Term) : Nat → Term
  | 0 => e ⬝ T
  | i+1 => lookup (e ⬝ F) i

theorem lookup_congr {e e' : Term} (h : Conv e e') (i : Nat) :
    Conv (lookup e i) (lookup e' i) := by
  induction i generalizing e e' with
  | zero => exact l h _
  | succ _ ih => exact ih (l h F)

theorem lookup_shift (e : Term) (i : Nat) :
    (lookup e i).rename Nat.succ = lookup (e.rename Nat.succ) i := by
  induction i generalizing e with
  | zero => rfl
  | succ _ ih => exact ih (e ⬝ F)

/-- A new binder captures exactly index zero. -/
theorem lookup_extend (e : Term) (i : Nat) :
    Conv (lookup (cons ⬝ var 0 ⬝ e.rename Nat.succ) i) (up (lookup e) i) := by
  have pair (a b c : Term) : Conv (cons ⬝ a ⬝ b ⬝ c) (c ⬝ a ⬝ b) :=
    (toHead (beta₃ _ a b c)).conv
  cases i with
  | zero => exact (pair _ _ T).trans (yes _ _)
  | succ i =>
    rw [lookup, up, lookup_shift]
    exact lookup_congr ((pair _ _ F).trans (no _ _)) i

theorem lookup_iter (i : Nat) (e : Term) : Conv (iter skip first i ⬝ e) (lookup e i) := by
  induction i generalizing e with
  | zero => exact (Beta.root (var 0 ⬝ T) e).conv
  | succ i ih =>
    exact (toHead (beta₂ (var 1 ⬝ (var 0 ⬝ F)) (iter skip first i) e)).conv.trans
      (ih (e ⬝ F))

theorem interpret (t e : Term) : Conv (program t ⬝ e) (t.subst (lookup e)) := by
  induction t generalizing e with
  | var i => exact lookup_iter i e
  | app s t ih ik =>
    exact (toHead (beta₃ (var 2 ⬝ var 0 ⬝ (var 1 ⬝ var 0)) (program s) (program t) e)).conv.trans
      (both (ih e) (ik e))
  | lam t ih =>
    have h := (toHead (beta₂ (lam (var 2 ⬝ (cons ⬝ var 0 ⬝ var 1))) (program t) e)).conv
    simp only [Term.subst, up, args, cons_closed.subst, (program_closed _).rename] at h
    exact h.trans (((ih _).trans (Conv_subst t (lookup_extend e))).map lam Beta.lam)

/-- The fixed representative passed to the continuation. -/
def payload (t : Term) := program t ⬝ I

theorem payload_closed (t : Term) : (payload t).Closed := fun f => ⟨program_closed t f, ic f⟩

theorem payload_conv {t : Term} (h : t.Closed) : Conv (payload t) t := by
  simpa only [payload, h.subst] using interpret t I

end Tronci.Storage
