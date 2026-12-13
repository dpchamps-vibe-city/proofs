import Submission.Calls

/-!
# Separation from a shift

A call whose argument ends in a variable cannot return to the same function and
argument, even with a different offset. This replaces the strictly increasing
sequence of duplication counts in Imamura's proof. The rank below need not be
well-founded; we only use strict progress along finite paths.
-/

namespace BOmega.Machine
open Term Relation

variable {s t u : State}

/-- Lexicographic increase of (argument size, function's rightmost marker,
negative function size), independent of offset. -/
def Advances (s t : State) : Prop :=
  nodes s.arg < nodes t.arg ∨
  (nodes s.arg = nodes t.arg ∧ (marker s.fn < marker t.fn ∨
    (marker s.fn = marker t.fn ∧ nodes t.fn < nodes s.fn)))

theorem Advances.trans (h : Advances s t) (h' : Advances t u) : Advances s u := by
  unfold Advances at *
  omega

theorem Move.progress (h : Move s t) (ha : marker s.arg = 1) :
    marker t.arg = 1 ∧ Advances s t := by
  cases h with
  | dup =>
    -- The function changes from ω to a term ending in a variable.
    exact ⟨ha, .inr ⟨rfl, .inl (Nat.lt_of_lt_of_eq Nat.zero_lt_one ha.symm)⟩⟩
  | inner =>
    -- Passing from B f g to g preserves the marker and shrinks the function.
    exact ⟨ha, .inr ⟨rfl, .inr ⟨rfl, by simp only [nodes]; omega⟩⟩⟩
  | outer he =>
    -- The argument has grown strictly during the terminating inner call.
    exact ⟨he.growth.1.trans ha, .inl he.growth.2⟩

theorem path_progress (h : Path s t) (ha : marker s.arg = 1) :
    marker t.arg = 1 ∧ (s = t ∨ Advances s t) := by
  induction h with
  | refl => exact ⟨ha, .inl rfl⟩
  | tail _ hm ih =>
    obtain ⟨hend, hp⟩ := hm.progress ih.1
    refine ⟨hend, .inr ?_⟩
    rcases ih.2 with rfl | hst
    · exact hp
    · exact hst.trans hp

private theorem no_offset_change (h : Path s t) (ha : marker s.arg = 1)
    (hf : s.fn = t.fn) (hab : s.arg = t.arg) : s.offset = t.offset := by
  rcases (path_progress h ha).2 with rfl | adv
  · rfl
  · simp [Advances, hf, hab] at adv

/-- Starting the same call with one extra preceding variable cannot give the
same run if the argument ends in a variable. -/
theorem marked_separation (ha : marker s.arg = 1) : run s ≠ shift 1 (run s) := by
  intro heq
  obtain ⟨u, h, h'⟩ : Join Path s (s.shift 1) := Quotient.exact (s := sameRun) heq
  have hu := (path_progress h ha).1
  -- From the shifted start we reach both u and its shift, so they are comparable.
  rcases ReflTransGen.total_of_right_unique Move.deterministic h' (shift_path h 1) with h₁ | h₂
  · have bad := no_offset_change h₁ hu rfl rfl
    simp [State.shift] at bad
  · have bad := no_offset_change h₂ hu rfl rfl
    simp [State.shift] at bad

def State.Clean (s : State) : Prop := weight s.fn = 0 ∧ weight s.arg = 0

theorem clean_path (h : Path s t) (hc : s.Clean) : t.Clean ∧ t.offset = s.offset := by
  induction h with
  | refl => exact ⟨hc, rfl⟩
  | tail _ hm ih =>
    obtain ⟨⟨hf, ha⟩, hk⟩ := ih
    cases hm with
    | dup => exact ⟨⟨ha, ha⟩, hk⟩
    | inner =>
      simp only [weight, Nat.zero_add, Nat.add_eq_zero_iff] at hf
      exact ⟨⟨hf.2, ha⟩, by simpa only [hf.1, Nat.add_zero] using hk⟩
    | outer he =>
      simp only [weight, Nat.zero_add, Nat.add_eq_zero_iff] at hf
      exact ⟨⟨hf.1, he.clean hf.2 ha⟩, hk⟩

/-- Divergence while evaluating the closed part cannot hide a shift either. -/
theorem clean_separation (hc : s.Clean) : run s ≠ shift 1 (run s) := by
  intro heq
  obtain ⟨u, h, h'⟩ : Join Path s (s.shift 1) := Quotient.exact (s := sameRun) heq
  have bad := (clean_path h hc).2.symm.trans (clean_path h' hc).2
  simp [State.shift] at bad

end BOmega.Machine
