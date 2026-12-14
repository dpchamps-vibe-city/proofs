import Submission.Basic
import Submission.Standard

/-!
Nour (1996), arXiv:0905.0551, §3: no context can separate the first positive
padded identity from *all* the later ones by returning distinct variables.
We follow the open-head argument, counting arguments rather than storing a stack.
-/
namespace Tronci.Nour
open Term Machine Queries Relation

/-- `pₙ` ignores `n` arguments, then behaves as the identity. -/
def pad : Nat → Term
  | 0 => lam (var 0)
  | n + 1 => lam (pad n)

theorem pad_closed (n : Nat) : (pad n).Closed := by
  induction n with
  | zero => exact fun i => Nat.zero_ne_add_one i
  | succ n ih => exact fun i => ih (i + 1)

theorem pad_normal (n : Nat) : (pad n).Normal := by
  induction n with
  | zero => intro _ h; cases h with | lam h => cases h
  | succ n ih => intro _ h; cases h with | lam h => exact ih _ h

theorem pad_injective : Function.Injective pad := by
  intro m n h
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => cases n <;> simp [pad] at h
  | succ m ih => cases n with
    | zero => cases m <;> simp [pad] at h
    | succ n => exact congrArg Nat.succ (ih (lam.inj h))

theorem pad_app (n : Nat) (a : Term) : Conv (pad (n + 1) ⬝ a) (pad n) := by
  simpa only [pad, inst, (pad_closed n).subst] using (Beta.root (pad n) a).conv

/-- A lambda or a spine redex, as opposed to a variable with arguments. -/
private def Active (t : Term) : Prop := (∃ u, t = lam u) ∨ ∃ u, SpineStep t u

private theorem active_app (t a : Term) : Active (t ⬝ a) ↔ Active t := by
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · cases h
    · cases h with
      | root => exact .inl ⟨_, rfl⟩
      | app _ e => exact .inr ⟨_, e⟩
  · rintro (⟨_, rfl⟩ | ⟨_, e⟩)
    · exact .inr ⟨_, .root _ _⟩
    · exact .inr ⟨_, .app _ e⟩

/-- The hole is demanded with `k` arguments. They can themselves contain the
hole; the first `k` binders of `pₙ₊ₖ` discard them regardless of their contents. -/
private def Demand (t : Term) : Prop := ∃ k, ∀ n, Conv (t.inst (pad (n + k))) (pad n)

private theorem active_inst (t x : Term) (h : Active (t.inst x)) : Active t ∨ Demand t := by
  induction t with
  | var i => cases i with
    | zero => exact .inr ⟨0, fun n => Conv.refl _⟩
    | succ i => rcases h with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  | lam => exact .inl (.inl ⟨_, rfl⟩)
  | app t a ih _ =>
    rcases ih ((active_app (t.inst x) (a.inst x)).mp h) with ht | ⟨k, hk⟩
    · exact .inl ((active_app t a).mpr ht)
    · refine .inr ⟨k + 1, fun n => ?_⟩
      rw [← Nat.add_assoc, Nat.add_right_comm n k 1]
      exact (l (hk (n + 1)) _).trans (pad_app n _)

/-- Pull a successful spine computation back through a substitution. Either the
answer is independent of the input, or we reach a first demand of fixed arity. -/
private theorem observe {t x : Term} {i : Nat} (run : Steps (t.inst x) (var i)) :
    (∀ y, Conv (t.inst y) (var i)) ∨ Demand t := by
  generalize eq : t.inst x = a at run
  induction run using ReflTransGen.head_induction_on generalizing t with
  | refl =>
    cases t with
    | var j => cases j with
      | zero => exact .inr ⟨0, fun _ => Conv.refl _⟩
      | succ j => exact .inl (fun _ => eq ▸ Conv.refl _)
    | lam | app => contradiction
  | head step _ ih =>
    rw [← eq] at step
    rcases active_inst t x (.inr ⟨_, step⟩) with (⟨_, rfl⟩ | ⟨u, e⟩) | d
    · cases step
    · have pre (y) := (e.subst (single y)).beta.conv
      rcases ih (t := u) ((e.subst (single x)).deterministic step) with h | ⟨k, hk⟩
      · exact .inl (fun y => (pre y).trans (h y))
      · exact .inr ⟨k, fun n => (pre _).trans (hk n)⟩
    · exact .inr d

theorem no_test (t : Term) (first : Conv (t.inst (pad 1)) (var 0))
    (later : ∀ n, Conv (t.inst (pad (n + 2))) (var 1)) : False := by
  have normal (i : Nat) : (var i).Normal := by intro _ h; cases h
  rcases observe (StdRed.to_var first) with same | ⟨k, hk⟩
  · have bad := (same (pad 2)).symm.trans (later 0)
    cases bad.eq_of_normal (normal 0) (normal 1)
  · have e := hk 2
    rw [Nat.add_comm 2 k] at e
    have bad := e.symm.trans (later k)
    cases bad.eq_of_normal (pad_normal 2) (normal 1)

end Tronci.Nour
