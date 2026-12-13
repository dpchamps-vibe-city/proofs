import Support.Nour

/-!
# Nour's two-function conjecture at all finite arities (catalogue #17)

Karim Nour, *A conjecture on numeral systems*, Notre Dame J. Formal Logic 38 (1997),
270–275, <https://arxiv.org/html/0905.0755> (formulas transcribed in Unicode).

§3, unnumbered definitions:

> A numeral system is an infinite sequence of different closed βη-normal λ-terms
> d = d₀, d₁, ..., dₙ, ... .
> A numeral system is called adequate iff it possesses closed λ-terms for Successor,
> Predecessor, and Zero Test.
> A total numeric function φ : ℕᵖ → ℕ is λ-definable with respect to a numeral system d iff
> ∃ Fφ ∀ n₁, ..., nₚ ∈ ℕ (Fφ dₙ₁ ... dₙₚ) ≃β dφ(n₁,...,nₚ)

§3, Theorem 1 (H. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, 1984):

> A numeral system d is adequate iff all total recursive functions are λ-definable
> with respect to d.

§4, Conjecture:

> There are no total recursive functions f, g : ℕ → ℕ such that : for all numeral systems d,
> f, g are λ-definable iff all total recursive functions are λ-definable with respect to d.

Known refutation: `nour_two_function_counterexample` establishes the pair criterion for
adequacy. The forward implication of Theorem 1 and the literal refutation are separate
proof targets, not hypotheses here. The definitions and unary check follow the all-arities
prototype in `nour_two_function_counterexample/independent-review.md`.
-/

namespace Nour
open Tronci

/-- §3, λ-definability. One possibly open term works for every tuple. `List.ofFn` lists
coordinates in order; the left fold applies the term to each numeral, not to a tuple code. -/
def RepN (d : ℕ → Term) {p : ℕ} (h : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ H : Term, ∀ ns : Fin p → ℕ,
    Conv ((List.ofFn fun i => d (ns i)).foldl Term.app H) (d (h ns))

/-- §3, Theorem 1: “all total recursive functions” at every finite arity. Mathlib's
`Computable` applies to total maps on the standard computably encoded finite tuples. -/
def AllRec (d : ℕ → Term) : Prop :=
  ∀ (p : ℕ) (h : (Fin p → ℕ) → ℕ), Computable h → RepN d h

/-- §4, Conjecture. The two unary functions are fixed before the numeral system is chosen.
Only their representatives may depend on the system. -/
def Conjecture : Prop :=
  ¬ ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧
    ∀ d, IsNumeralSystem d → ((Rep d f ∧ Rep d g) ↔ AllRec d)

/-! ## Arity and argument order checks -/

/-- The unique empty tuple needs no applications: the output numeral itself suffices. -/
theorem nullary (d : ℕ → Term) (h : (Fin 0 → ℕ) → ℕ) : RepN d h := by
  refine ⟨d (h Fin.elim0), fun ns => ?_⟩
  have e : ns = Fin.elim0 := funext (fun i => i.elim0)
  subst ns
  simp only [List.ofFn_zero, List.foldl_nil]
  exact Conv.refl _

/-- Including arity zero does not strengthen the positive-arity reading of Theorem 1. -/
theorem allRec_iff_pos (d : ℕ → Term) : AllRec d ↔
    ∀ (p : ℕ), 0 < p → ∀ h : (Fin p → ℕ) → ℕ, Computable h → RepN d h := by
  refine ⟨fun a p _ => a p, fun a p h c => ?_⟩
  cases p with
  | zero => exact nullary d h
  | succ p => exact a _ (Nat.succ_pos p) h c

/-- §3 at arity one agrees with `Rep`, including its closed-witness convention (`rep_iff`). -/
theorem unary {d : ℕ → Term} (hd : IsNumeralSystem d) (h : ℕ → ℕ) :
    Rep d h ↔ RepN d (fun ns : Fin 1 → ℕ => h (ns 0)) := by
  rw [rep_iff hd]
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨H, fun ns => by simpa [List.ofFn_succ] using hH (ns 0)⟩
  · rintro ⟨H, hH⟩
    exact ⟨H, fun n => by simpa [List.ofFn_succ] using hH (fun _ => n)⟩

/-- The unary functions tested in §4 are among the functions quantified over in §3. -/
theorem AllRec.unary_rep {d : ℕ → Term} (a : AllRec d) (hd : IsNumeralSystem d)
    {h : ℕ → ℕ} (c : Computable h) : Rep d h := by
  apply (unary hd h).mpr
  apply a 1
  exact c.comp (Computable.fin_app.comp Computable.id (Computable.const (0 : Fin 1)))

/-- Nour's `F = λx.λy.y` (§2) selects the second argument in the §3 application spine. -/
theorem F_second (d : ℕ → Term) (ns : Fin 2 → ℕ) :
    Conv ((List.ofFn fun i => d (ns i)).foldl Term.app F) (d (ns 1)) := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
  exact (Beta.appL _ (.root _ _)).conv.trans (Beta.root _ _).conv

theorem repN_second (d : ℕ → Term) : RepN d (fun ns : Fin 2 → ℕ => ns 1) :=
  ⟨F, F_second d⟩

/-- On any numeral system the very same term cannot represent the first projection. -/
theorem not_F_first {d : ℕ → Term} (hd : IsNumeralSystem d) :
    ¬ ∀ ns : Fin 2 → ℕ, Conv ((List.ofFn fun i => d (ns i)).foldl Term.app F) (d (ns 0)) := by
  intro h
  have e : Conv (d 1) (d 0) := (F_second d Fin.val).symm.trans (h Fin.val)
  exact Nat.one_ne_zero (hd.distinct (e.eq_of_normal (hd.normal 1).1 (hd.normal 0).1))

end Nour
