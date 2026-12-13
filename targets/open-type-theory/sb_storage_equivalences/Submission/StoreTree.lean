import Support.TronciQuote
import Submission.Environment

/-!
# From quotation to proper storage

Consume any presentation of a Church tree with continuation-passing handlers.
Even though its presentation is arbitrary up to beta, only *our* constructors
are inserted into the final payload. In particular, a variable's index is
itself passed through a Church storage operator.
-/
namespace Tronci.Storage
open Term Machine Queries

/-- Expose all three handlers, including when there are redexes between binders. -/
theorem open₃ {t body : Term} (h : StdRed t (lam (lam (lam body)))) (x y z : Term) :
    ∃ b, StdRed b body ∧ Steps (t ⬝ x ⬝ y ⬝ z) (b.subst (triple x y z)) := by
  obtain ⟨_, hb, steps⟩ := open₂ h x y
  cases hb with
  | @lam _ b _ k rest =>
    refine ⟨b, rest, ?_⟩
    have next := liftσ k (args x y)
    rw [Term.subst] at next
    rw [triple, ← enter]
    exact (liftL (steps.trans next) z).tail (.root _ _)

/-- Expose just the left spine; keep the argument's standard reduction in reserve. -/
theorem unary {b u : Term} {i : Nat} (h : StdRed b (var i ⬝ u)) (σ : Nat → Term) :
    ∃ a, StdRed a u ∧ Steps (b.subst σ) (σ i ⬝ a.subst σ) := by
  cases h with
  | app e hf ha =>
    cases hf with
    | var k => exact ⟨_, ha, liftσ (e.trans (liftL k _)) σ⟩

theorem binary {b u w : Term} {i : Nat} (h : StdRed b (var i ⬝ u ⬝ w)) (σ : Nat → Term) :
    ∃ a c, StdRed a u ∧ StdRed c w ∧ Steps (b.subst σ) (σ i ⬝ a.subst σ ⬝ c.subst σ) := by
  cases h with
  | app e hf hc =>
    obtain ⟨_, ha, run⟩ := unary hf σ
    exact ⟨_, _, ha, hc, (liftσ e σ).trans (liftL run _)⟩

-- `wrap C k x = k (C x)`. For an application, visit the right child
-- only after the left one has delivered its exact syntax to `middle`.
def wrap := lam (lam (lam (var 1 ⬝ (var 2 ⬝ var 0))))
def middle := lam (lam (lam (var 2 ⬝ (wrap ⬝ (applyAt ⬝ var 0) ⬝ var 1))))
def onApp := lam (lam (lam (var 2 ⬝ (middle ⬝ var 1 ⬝ var 0))))
def onLam := lam (lam (var 1 ⬝ (wrap ⬝ abstractAt ⬝ var 0)))
def handlers := triple (store skip first) onApp onLam

theorem wrap_closed : wrap.Closed := by simp [wrap, Closed, Fresh]
theorem middle_closed : middle.Closed := by simp [middle, wrap, applyAt, Closed, Fresh]
theorem onApp_closed : onApp.Closed := by simp [onApp, middle, wrap, applyAt, Closed, Fresh]
theorem onLam_closed : onLam.Closed := by simp [onLam, wrap, abstractAt, cons, Closed, Fresh]

theorem wrap_run (c k x : Term) : HeadRed (wrap ⬝ c ⬝ k ⬝ x) (k ⬝ (c ⬝ x)) :=
  toHead (beta₃ _ c k x)

theorem body_run (t : Term) {b : Term} (h : StdRed b (codeBody t)) (k : Term) :
    HeadRed (b.subst handlers ⬝ k) (k ⬝ program t) := by
  induction t generalizing k b with
  | var i =>
    obtain ⟨a, ha, run⟩ := unary h handlers
    have num : Conv (a.subst handlers) (church i) := by
      simpa only [(church_closed i).subst] using cv_sub ha.conv handlers
    exact (toHead (liftL run k)).trans (store_run skip_closed first_closed num k)
  | lam t ih =>
    obtain ⟨a, ha, run⟩ := unary h handlers
    have step := beta₂ (var 1 ⬝ (wrap ⬝ abstractAt ⬝ var 0)) (a.subst handlers) k
    simp only [Term.subst, args, wrap_closed.subst, abstract_closed.subst] at step
    exact (toHead ((liftL run k).trans step)).trans
      ((ih ha _).trans (wrap_run abstractAt k _))
  | app s t ih ik =>
    obtain ⟨a, c, ha, hc, run⟩ := binary h handlers
    let x := a.subst handlers
    let y := c.subst handlers
    have step := beta₃ (var 2 ⬝ (middle ⬝ var 1 ⬝ var 0)) x y k
    have next := beta₃ (var 2 ⬝ (wrap ⬝ (applyAt ⬝ var 0) ⬝ var 1)) y k (program s)
    simp only [Term.subst, triple, push, args, middle_closed.subst, wrap_closed.subst,
      apply_closed.subst] at step next
    apply (toHead ((liftL run k).trans step)).trans
    apply (ih ha _).trans
    apply (toHead next).trans
    exact (ik hc _).trans (wrap_run (applyAt ⬝ program s) k _)

def finish := lam (lam (var 1 ⬝ (var 0 ⬝ I)))

theorem finish_closed : finish.Closed := by simp [finish, I, Closed, Fresh]

theorem tree_run {s t : Term} (h : Conv s (syntaxCode t)) (k : Term) :
    HeadRed (s ⬝ store skip first ⬝ onApp ⬝ onLam ⬝ (finish ⬝ k)) (k ⬝ payload t) := by
  obtain ⟨b, hb, start⟩ := open₃ (StdRed.of_conv h (syntaxCode_normal t))
    (store skip first) onApp onLam
  apply (toHead (liftL start (finish ⬝ k))).trans
  apply (body_run t hb _).trans
  exact toHead (beta₂ (var 1 ⬝ (var 0 ⬝ I)) k (program t))

def fromQuoter (Q : Term) := lam (lam
  (Q ⬝ var 1 ⬝ store skip first ⬝ onApp ⬝ onLam ⬝ (finish ⬝ var 0)))

theorem storage_of_quoter {d : Nat → Term} (hc : ∀ n, (d n).Closed)
    {Q : Term} (hq : IsQuoter d Q) : IsStorageOperator d (fromQuoter Q) := by
  apply (isStorageOperator_iff _ _).mpr
  have hs := store_closed skip_closed first_closed
  constructor
  · intro i
    simp [fromQuoter, Fresh, hq.1 _, hs _, onApp_closed _, onLam_closed _, finish_closed _]
  intro n
  refine ⟨payload (d n), payload_closed _, payload_conv (hc n), ?_⟩
  intro θ hθ k
  have start := beta₂ (Q ⬝ var 1 ⬝ store skip first ⬝ onApp ⬝ onLam ⬝ (finish ⬝ var 0)) θ k
  simp only [Term.subst, args, hq.1.subst, hs.subst, onApp_closed.subst, onLam_closed.subst,
    finish_closed.subst] at start
  exact (toHead start).trans (tree_run (hq.2 n θ hθ) k)

end Tronci.Storage
