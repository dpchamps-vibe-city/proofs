import Submission.Model
import Submission.Progress

/-! # Closed terms cannot uniformly select fixed points -/

namespace BOmega.Machine
open Term Answer

/-- A closed term either evaluates to a variable-free term, or diverges in a
call between variable-free terms. -/
inductive CleanAnswer : Answer → Prop where
  | finite {p} : weight p = 0 → CleanAnswer (val p)
  | infinite {s : State} : s.Clean → CleanAnswer (loop (run s))

theorem CleanAnswer.act {u v : Answer} (hu : CleanAnswer u) (hv : CleanAnswer v) :
    CleanAnswer (Machine.act u v) := by
  cases hu with
  | infinite hs => exact .infinite hs
  | @finite f hf =>
    cases hv with
    | infinite hs =>
      rw [Machine.act, hf, shift_zero]
      exact .infinite hs
    | @finite a ha =>
      rw [Machine.act]
      by_cases h : Stops f a
      · obtain ⟨b, he⟩ := h
        rw [call_eval he]
        exact .finite (he.clean hf ha)
      · rw [call_loop h]
        exact .infinite ⟨hf, ha⟩

theorem interp_clean {Y : Term} (h : Y.Closed) : CleanAnswer (interp Y) := by
  induction Y with
  | B | ω => exact .finite rfl
  | var => exact False.elim h
  | app _ _ ihf iha => exact (ihf h.1).act (iha h.2)

/-- Conversion at one variable is already impossible. -/
theorem separate {Y : Term} (h : Y.Closed) (i : Nat) :
    ¬ Conv (Y ⬝ var i) (var i ⬝ (Y ⬝ var i)) := by
  intro he
  have eq := conv_sound he
  simp only [interp] at eq
  generalize hy : interp Y = u at eq
  have hc := interp_clean h
  rw [hy] at hc
  cases hc with
  | infinite hs =>
    -- Evaluating Y itself diverges, before reaching the argument.
    exact clean_separation hs (Answer.loop.inj eq)
  | @finite p _ =>
    change call p (var i) = act (val (var i)) (call p (var i)) at eq
    by_cases hp : Stops p (var i)
    · -- The two finite values would differ in their number of variables.
      obtain ⟨b, hb⟩ := hp
      rw [call_eval hb, act, call_var] at eq
      have bad := congrArg weight (Answer.val.inj eq)
      simp [weight] at bad
    · -- Applying the finite value to the variable diverges on a marked call.
      rw [call_loop hp] at eq
      exact marked_separation (s := ⟨p, var i, 0⟩) rfl (Answer.loop.inj eq)

end BOmega.Machine
