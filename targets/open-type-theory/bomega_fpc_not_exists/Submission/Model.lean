import Submission.Calls

/-!
# An algebra for B and ω

Finite results are terms; divergent results are runs. A divergent function
absorbs its argument, while a finite function in front of a divergent argument
shifts that run. The B and ω identities therefore hold even for divergent
inputs, which is essential to soundness for unrestricted conversion.
-/

namespace BOmega.Machine
open Term

inductive Answer where
  | val (t : Term)
  | loop (r : Run)

open Answer

noncomputable section

/-- Apply two finite values. If no evaluation returns, remember the call. -/
def call (f a : Term) : Answer := by
  classical
  exact if h : Stops f a then val (Classical.choose h) else loop (run ⟨f, a, 0⟩)

def act : Answer → Answer → Answer
  | loop r, _ => loop r
  | val f, loop r => loop (shift (weight f) r)
  | val f, val a => call f a

variable {f a b : Term}

theorem call_eval (h : Eval f a b) : call f a = val b := by
  have hs : Stops f a := ⟨b, h⟩
  unfold call
  rw [dite_eq_left hs, Eval.unique (Classical.choose_spec hs) h]

theorem call_loop (h : ¬ Stops f a) : call f a = loop (run ⟨f, a, 0⟩) := by
  unfold call
  rw [dite_eq_right h]

theorem call_dup (a : Term) : call ω a = call a a := by
  by_cases h : Stops a a
  · obtain ⟨b, he⟩ := h
    rw [call_eval he.dup, call_eval he]
  · have hn : ¬ Stops ω a := by
      rintro ⟨b, hb⟩
      cases hb with
      | inert hi => exact hi.1 rfl
      | dup he => exact h ⟨_, he⟩
    rw [call_loop hn, call_loop h]
    exact congrArg loop Move.dup.run_eq

theorem call_comp (f g a : Term) : call (B ⬝ f ⬝ g) a = act (val f) (call g a) := by
  by_cases hg : Stops g a
  · obtain ⟨b, he⟩ := hg
    rw [call_eval he, act]
    by_cases hf : Stops f b
    · obtain ⟨c, he'⟩ := hf
      rw [call_eval (Eval.comp he he'), call_eval he']
    · have hn : ¬ Stops (B ⬝ f ⬝ g) a := by
        rintro ⟨c, hc⟩
        cases hc with
        | inert hi => exact hi.2 _ _ rfl
        | comp he₁ he₂ =>
          cases he.unique he₁
          exact hf ⟨_, he₂⟩
      rw [call_loop hn, call_loop hf]
      exact congrArg loop (Move.outer he).run_eq
  · have hn : ¬ Stops (B ⬝ f ⬝ g) a := by
      rintro ⟨c, hc⟩
      cases hc with
      | inert hi => exact hi.2 _ _ rfl
      | comp he _ => exact hg ⟨_, he⟩
    rw [call_loop hn, call_loop hg, act, shift_run]
    simp only [State.shift, Nat.add_zero]
    have hm : Move ⟨B ⬝ f ⬝ g, a, 0⟩ ⟨g, a, 0 + weight f⟩ := .inner hg
    rw [Nat.zero_add] at hm
    exact congrArg loop hm.run_eq

@[simp] theorem call_B (a : Term) : call B a = val (B ⬝ a) :=
  call_eval (.inert (by simp [Inert]))

@[simp] theorem call_B₁ (f a : Term) : call (B ⬝ f) a = val (B ⬝ f ⬝ a) :=
  call_eval (.inert (by simp [Inert]))

@[simp] theorem call_var (i : Nat) (a : Term) : call (var i) a = val (var i ⬝ a) :=
  call_eval (.inert (by simp [Inert]))

theorem act_ω (u : Answer) : act (val ω) u = act u u := by
  cases u with
  | val a => exact call_dup a
  | loop r => simp [act, weight]

theorem act_B (u v w : Answer) :
    act (act (act (val B) u) v) w = act u (act v w) := by
  cases u with
  | loop => simp [act, weight]
  | val f =>
    cases v with
    | loop => simp [act, weight]
    | val g =>
      cases w with
      | loop => simp [act, weight, shift_add]
      | val a => simp [act, call_comp]

def interp : Term → Answer
  | var i => val (var i)
  | B => val B
  | ω => val ω
  | f ⬝ a => act (interp f) (interp a)

theorem step_sound {s t : Term} (h : Step s t) : interp s = interp t := by
  induction h with
  | ruleB x y z => exact act_B (interp x) (interp y) (interp z)
  | ruleω x => exact act_ω (interp x)
  | appL _ _ ih => simp only [interp, ih]
  | appR _ _ ih => simp only [interp, ih]

theorem conv_sound {s t : Term} (h : Conv s t) : interp s = interp t := by
  unfold Conv at h
  induction h with
  | rel _ _ hst => exact step_sound hst
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end
end BOmega.Machine
