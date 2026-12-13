import Submission.Evaluation

/-!
# Divergent calls

To follow a divergent call, go to its first divergent subcall. For composition,
if the inner call diverges, the outer function stays to its left forever, so
add its weight to the offset. Otherwise the inner result is passed to the outer
function. We can define these transitions without restricting the state space:
we only use their equations to interpret calls with no finite result.

Joinability of these deterministic transitions identifies computations that
agree from some point on. This avoids constructing actual infinite sequences.
-/

namespace BOmega.Machine
open Term Relation

structure State where
  fn : Term
  arg : Term
  offset : Nat

def State.shift (n : Nat) (s : State) : State := { s with offset := n + s.offset }

inductive Move : State → State → Prop where
  | dup {a k} : Move ⟨ω, a, k⟩ ⟨a, a, k⟩
  | inner {f g a k} : ¬ Stops g a → Move ⟨B ⬝ f ⬝ g, a, k⟩ ⟨g, a, k + weight f⟩
  | outer {f g a b k} : Eval g a b → Move ⟨B ⬝ f ⬝ g, a, k⟩ ⟨f, b, k⟩

theorem Move.deterministic : Relator.RightUnique Move := by
  intro s t u ht hu
  cases ht with
  | dup => cases hu; rfl
  | inner hn =>
    cases hu with
    | inner => rfl
    | outer h => exact (hn ⟨_, h⟩).elim
  | outer h =>
    cases hu with
    | inner hn => exact (hn ⟨_, h⟩).elim
    | outer h' => rw [h.unique h']

theorem Move.shift {s t : State} (h : Move s t) (n : Nat) :
    Move (s.shift n) (t.shift n) := by
  cases h with
  | dup => exact .dup
  | inner hn => simp only [State.shift, ← Nat.add_assoc]; exact .inner hn
  | outer he => exact .outer he

abbrev Path := ReflTransGen Move

theorem shift_path {s t : State} (h : Path s t) (n : Nat) : Path (s.shift n) (t.shift n) := by
  induction h with
  | refl => exact .refl
  | tail _ hm ih => exact ih.tail (hm.shift n)

def sameRun : Setoid State where
  r := Join Path
  iseqv := equivalence_join_reflTransGen (by
    intro s t u ht hu
    cases Move.deterministic ht hu
    exact ⟨_, .refl, .refl⟩)

abbrev Run := Quotient sameRun

def run (s : State) : Run := Quotient.mk sameRun s

theorem Move.run_eq {s t : State} (h : Move s t) : run s = run t :=
  Quotient.sound (s := sameRun) (show Join Path s t from ⟨t, .single h, .refl⟩)

def shift (n : Nat) : Run → Run :=
  Quotient.lift (s := sameRun) (fun s => run (s.shift n)) (by
    intro s t h
    obtain ⟨u, hsu, htu⟩ := (show Join Path s t from h)
    exact Quotient.sound (s := sameRun) (show Join Path (s.shift n) (t.shift n) from
      ⟨u.shift n, shift_path hsu n, shift_path htu n⟩))

theorem shift_run (n : Nat) (s : State) : shift n (run s) = run (s.shift n) := rfl

@[simp] theorem shift_zero (r : Run) : shift 0 r = r := by
  induction r using Quotient.inductionOn with
  | _ s =>
    change run (s.shift 0) = run s
    simp [State.shift]

theorem shift_add (m n : Nat) (r : Run) : shift (m + n) r = shift m (shift n r) := by
  induction r using Quotient.inductionOn with
  | _ s =>
    change run (s.shift (m + n)) = run ((s.shift n).shift m)
    simp [State.shift, Nat.add_assoc]

end BOmega.Machine
