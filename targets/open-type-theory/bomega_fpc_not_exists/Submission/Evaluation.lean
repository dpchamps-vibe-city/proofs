import Support.BOmega

/-!
# Terminating application calls

We build a model of the B and ω equations. The finite values are represented by
terms. The model will also have values for nonterminating computations. `Eval`
specifies just the *terminating* calls, with both inputs already values. There
is no need to restrict the carrier to normal forms: `Eval` only looks at the
outer shape of its first argument.

The strategy and the use of prefix counts are inspired by T. Imamura,
*Bluebirds and mockingbirds cannot produce a fixed-point combinator*,
arXiv:2609.21765v2. We use call states instead of infinite traces.
-/

namespace BOmega.Machine
open Term

/-- Number of variable leaves (all variable names count). -/
def weight : Term → Nat
  | var _ => 1
  | B | ω => 0
  | f ⬝ a => weight f + weight a

/-- One if the rightmost leaf is a variable, zero otherwise. -/
def marker : Term → Nat
  | var _ => 1
  | B | ω => 0
  | _ ⬝ a => marker a

def nodes : Term → Nat
  | f ⬝ a => nodes f + nodes a + 1
  | _ => 1

/-- The application of `f` to a value does not trigger either equation. -/
def Inert (f : Term) : Prop := f ≠ ω ∧ ∀ u v, f ≠ B ⬝ u ⬝ v

inductive Eval : Term → Term → Term → Prop where
  | inert {f a} : Inert f → Eval f a (f ⬝ a)
  | dup {a b} : Eval a a b → Eval ω a b
  | comp {f g a b c} : Eval g a b → Eval f b c → Eval (B ⬝ f ⬝ g) a c

def Stops (f a : Term) : Prop := ∃ b, Eval f a b

namespace Eval

variable {f a b c : Term}

theorem unique (h : Eval f a b) (h' : Eval f a c) : b = c := by
  induction h generalizing c with
  | inert hi =>
    cases h' with
    | inert => rfl
    | dup => exact (hi.1 rfl).elim
    | comp => exact (hi.2 _ _ rfl).elim
  | dup _ ih =>
    cases h' with
    | inert hi => exact (hi.1 rfl).elim
    | dup h => exact ih h
  | comp _ _ ihg ihf =>
    cases h' with
    | inert hi => exact (hi.2 _ _ rfl).elim
    | comp hg hf =>
      cases ihg hg
      exact ihf hf

/-- The rightmost leaf is retained, and the result strictly grows from the
argument. Strictness here uses the absence of an identity rule. -/
theorem growth (h : Eval f a b) : marker b = marker a ∧ nodes a < nodes b := by
  induction h with
  | inert => exact ⟨rfl, by simp only [nodes]; omega⟩
  | dup _ ih => exact ih
  | comp _ _ ihg ihf => exact ⟨ihf.1.trans ihg.1, Nat.lt_trans ihg.2 ihf.2⟩

theorem clean (h : Eval f a b) (hf : weight f = 0) (ha : weight a = 0) : weight b = 0 := by
  induction h with
  | inert => simp [weight, hf, ha]
  | dup _ ih => exact ih ha ha
  | comp _ _ ihg ihf =>
    simp only [weight, Nat.zero_add, Nat.add_eq_zero_iff] at hf
    exact ihf hf.1 (ihg hf.2 ha)

end Eval

end BOmega.Machine
