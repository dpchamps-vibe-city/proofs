import Support.Tronci
import Mathlib.Computability.Partrec

/-!
# Nour's two-function conjecture

Karim Nour, *A conjecture on numeral systems*, NDJFL 38 (1997), 270–275,
arXiv:0905.0755, §4 (notation transcribed in Unicode):

> Conjecture There are no total recursive functions f, g : ℕ → ℕ such that : for all numeral
> systems d, f, g are λ-definable iff all total recursive functions are λ-definable with respect to d.

§3, Theorem 1 (Barendregt): “A numeral system d is adequate iff all total recursive functions
are λ-definable with respect to d.” We target the refutation with *adequacy* on the right;
the all-arities bridge is cited, not formalized. The explicit pair specializes Sierpiński's
three-functions lemma (Fund. Math. 24 (1935), 210–211), not Banach's alternative proof.
The independence in Nour's Theorems 2–4 concerns three particular operations.

Known calibration (§2, Böhm Theorem): “If U, V are two distinct closed βη-normal λ-terms
then there is a closed λ-term W such that (W U) ≃β T and (W V) ≃β F.” Neither this nor
Theorem 1 is an assumption of the pair target.
-/

namespace Nour
open Tronci Tronci.Term

/-- §2: exclude a subterm `λx.(M x)` where x does not appear free in M.
In the body the bound x has index zero. -/
def EtaNormal : Term → Prop
  | var _ => True
  | app s t => EtaNormal s ∧ EtaNormal t
  | lam t => EtaNormal t ∧ ∀ u, t = u ⬝ var 0 → ¬ u.Fresh 0

/-- §2: a βη-normal term contains neither a β-redex nor an η-redex. -/
def BetaEtaNormal (t : Term) : Prop := t.Normal ∧ EtaNormal t

/-- §3: “A numeral system is an infinite sequence of different closed βη-normal λ-terms
 d = d₀, d₁, ..., dₙ, ...”. No operations are postulated. -/
structure IsNumeralSystem (d : ℕ → Term) : Prop where
  distinct : Function.Injective d
  closed : ∀ n, (d n).Closed
  normal : ∀ n, BetaEtaNormal (d n)

/-- §3, λ-definability `∃ Fφ ∀ n₁, ..., nₚ ∈ ℕ (Fφ dₙ₁ ... dₙₚ) ≃β dφ(n₁,...,nₚ)`
for p = 1. See `rep_iff` for the harmless closedness convention. -/
def Rep (d : ℕ → Term) (h : ℕ → ℕ) : Prop :=
  ∃ H : Term, H.Closed ∧ ∀ n, Conv (H ⬝ d n) (d (h n))

/-- §3: “A numeral system is called adequate iff it possesses closed λ-terms for Successor,
Predecessor, and Zero Test.” The predecessor equation only concerns `d (n+1)`. -/
def Adequate (d : ℕ → Term) : Prop :=
  (∃ S, IsSuccessor d S) ∧ (∃ P, IsPredecessor d P) ∧ (∃ Z, IsZeroTest d Z)

/-- Catalogue #17, Sierpiński's ψ: double the input. -/
def f (n : ℕ) := 2 * n

/-- Catalogue #17, split a definition on the two residue classes modulo two. -/
def weave (a b : ℕ → ℕ) (n : ℕ) := if n % 2 = 0 then a (n / 2) else b (n / 2)

/-- Nour §3, Lemma 1: the numeric form of the zero test. -/
def numericZero (n : ℕ) := if n = 0 then 0 else 1

/-- Catalogue #17, Sierpiński's φ: on 8n, 8n+4, 4n+2, 2n+1 return respectively
2n+1, the numeric zero test of n, n−1 (truncated), n+1. -/
def g := weave (weave (weave (fun n => f n + 1) numericZero) (fun n => n - 1)) Nat.succ

/-! ### Closing open witnesses (§§2–3) -/

theorem conv_subst {u v : Term} (e : Conv u v) (σ : ℕ → Term) :
    Conv (u.subst σ) (v.subst σ) := by
  unfold Conv at e
  induction e with
  | rel _ _ h =>
    exact Relation.reflTransGen_le_eqvGen Beta _ _
      (h.parallel.subst (fun i => Parallel.refl (σ i))).steps
  | refl => exact Conv.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

theorem subst_closed (t : Term) {σ : ℕ → Term} (hc : ∀ i, (σ i).Closed) :
    (t.subst σ).Closed := by
  suffices ∀ (u : Term) (ρ : ℕ → Term) (j : ℕ), (∀ i, (ρ i).Fresh j) → (u.subst ρ).Fresh j from
    fun j => this t σ j (fun i => hc i j)
  intro u
  induction u with
  | var i => exact fun _ _ h => h i
  | app _ _ ih ik => exact fun ρ j h => ⟨ih ρ j h, ik ρ j h⟩
  | lam _ ih =>
    intro ρ j h
    apply ih (up ρ) (j+1)
    rintro (_ | i)
    · exact Nat.zero_ne_add_one _
    · suffices ∀ (v : Term) (ξ : ℕ → ℕ) (k l : ℕ), (∀ m, ξ m = l → m = k) →
          v.Fresh k → (v.rename ξ).Fresh l from
        this _ Nat.succ j (j+1) (fun _ => Nat.succ.inj) (h i)
      intro v
      induction v with
      | var m => exact fun _ _ _ e hf he => hf (e m he)
      | app _ _ ih ik => exact fun ξ k l e hf => ⟨ih ξ k l e hf.1, ik ξ k l e hf.2⟩
      | lam _ ih =>
        intro ξ k l e hf
        apply ih (upRen ξ) (k+1) (l+1) _ hf
        rintro (_ | m) he
        · contradiction
        · exact congrArg Nat.succ (e m (Nat.succ.inj he))

/-- Nour does not require the representative to be closed. Replace all its free variables
by T; both the argument and the result are fixed by substitution. -/
theorem rep_iff {d : ℕ → Term} (hd : IsNumeralSystem d) (h : ℕ → ℕ) :
    Rep d h ↔ ∃ H : Term, ∀ n, Conv (H ⬝ d n) (d (h n)) := by
  constructor
  · rintro ⟨H, _, e⟩; exact ⟨H, e⟩
  · rintro ⟨H, e⟩
    refine ⟨_, subst_closed H (σ := fun _ => T) (by simp [T, Closed, Fresh]), fun n => ?_⟩
    simpa only [subst, (hd.closed n).subst, (hd.closed (h n)).subst] using
      conv_subst (e n) (fun _ => T)

/-! ### Sanity checks -/

theorem eta_matters : (lam (lam (var 1 ⬝ var 0))).Normal ∧
    ¬ EtaNormal (lam (lam (var 1 ⬝ var 0))) := by
  constructor
  · intro _ e
    cases e with | lam e => cases e with | lam e => cases e <;> rename_i h <;> cases h
  · exact fun h => h.1.2 (var 1) rfl (by decide : 1 ≠ (0 : ℕ))

/-- §3, example 1: Barendregt's `0 = I`, `n + 1 = ⟨F,n⟩`. The tail is closed. -/
def bar : ℕ → Term
  | 0 => lam (var 0)
  | n + 1 => lam (var 0 ⬝ F ⬝ bar n)

theorem bar_closed (n : ℕ) : (bar n).Closed := by
  induction n with
  | zero => simp [bar, Closed, Fresh]
  | succ n ih => exact fun i => ⟨⟨Nat.zero_ne_add_one _, by simp [F, Fresh]⟩, ih _⟩

theorem bar_system : IsNumeralSystem bar := by
  refine ⟨?_, bar_closed, ?_⟩
  · intro m
    induction m with
    | zero => intro n e; cases n <;> simp_all [bar]
    | succ m ih =>
      intro n e
      cases n with
      | zero => simp [bar] at e
      | succ n => exact congrArg Nat.succ (ih (app.inj (lam.inj e)).2)
  · intro n
    induction n with
    | zero =>
      refine ⟨?_, by simp [bar, EtaNormal]⟩
      intro _ h; cases h with | lam h => cases h
    | succ n ih =>
      refine ⟨?_, ⟨⟨⟨trivial, by simp [F, EtaNormal]⟩, ih.2⟩, ?_⟩⟩
      · intro _ h
        cases h with | lam h =>
          cases h with
          | appR _ h => exact ih.1 _ h
          | appL _ h =>
            cases h with
            | appL _ h => cases h
            | appR _ h => cases h with | lam h => cases h with | lam h => cases h
      · intro _ e
        have h := (app.inj e).2
        have hf := bar_closed n 0
        rw [h] at hf
        exact (hf rfl).elim

/-- §3, example 1: `S x = ⟨F,x⟩`, `P x = x F`, `Z x = x T`. -/
theorem bar_adequate : Adequate bar := by
  have pair (n : ℕ) (a : Term) : Conv (bar (n+1) ⬝ a) (a ⬝ F ⬝ bar n) := by
    simpa only [bar, inst, subst, (bar_closed n).subst, single, F, up] using
      (Beta.root (var 0 ⬝ F ⬝ bar n) a).conv
  refine ⟨⟨lam (lam (var 0 ⬝ F ⬝ var 1)), by simp [Closed, Fresh, F], fun n => ?_⟩,
    ⟨lam (var 0 ⬝ F), by simp [Closed, Fresh, F], fun n => ?_⟩,
    ⟨lam (var 0 ⬝ T), by simp [Closed, Fresh, T], ?_, fun n => ?_⟩⟩
  · have e := (Beta.root (lam (var 0 ⬝ F ⬝ var 1)) (bar n)).conv
    change Conv _ (lam (var 0 ⬝ F ⬝ (bar n).rename Nat.succ)) at e
    rwa [(bar_closed n).rename] at e
  · exact (Beta.root _ _).conv.trans ((pair n F).trans
      ((Beta.appL _ (.root _ _)).conv.trans (Beta.root _ _).conv))
  · exact (Beta.root _ _).conv.trans (Beta.root _ _).conv
  · exact (Beta.root _ _).conv.trans ((pair n T).trans
      ((Beta.appL _ (.root _ _)).conv.trans (Beta.root _ _).conv))

end Nour
