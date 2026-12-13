import Mathlib.Logic.Relation

/-!
# Tronci's conjecture in the pure λ-calculus

Trusted definitions for `tronci_*`. Source: Karim Nour, *Une réponse négative à la conjecture
de E. Tronci pour les systèmes numériques typés*, RAIRO 31(6) (1997), 539–558,
<https://www.numdam.org/item/ITA_1997__31_6_539_0/>. Numbering and quotations below follow
<https://arxiv.org/html/0905.0574#S3.SS1> (formulas transcribed in Unicode).

§3.1, after Theorem 8, **open**:

> E. Tronci a conjecturé le résultat suivant :
> Conjecture Un système numérique est adéquat s’il possède un opérateur de mise en mémoire.

The reverse implication is **known** (§3.1, calibration):

> Théorème 8 Chaque système numérique adéquat possède un opérateur de mise en mémoire.

Nour's proof uses the closed representatives `τₙ = S_dⁿ d₀` (successor iterated `n` times).
Theorem 9 is about System F only; the following remark even gives an untyped predecessor for
that example. As the abstract says: “La conjecture de E. Tronci reste sans solution en
λ-calcul pur.” We use Nour's closed `τₙ`, not the variant attributed to Krivine in §3.1.
-/

namespace Tronci

/-! ## Pure λ-terms (§2.1) -/

/-- Pure λ-terms modulo α (§2.1). At depth `k`, index `i < k` refers to the `i`-th enclosing λ
(innermost first); `k + f` refers to free variable `f`. Thus *every* term is meaningful,
including open presentations in the storage definition. -/
inductive Term : Type
  | var : Nat → Term
  | app : Term → Term → Term
  | lam : Term → Term
  deriving DecidableEq, Repr

/-- Left-associated application, as in Nour's `(O θ f)`. -/
scoped infixl:100 " ⬝ " => Term.app

namespace Term

/-- `t.Fresh f`: `f` is a “nouvelle variable” for `t` (§3.1), i.e. not free in it. -/
def Fresh : Term → Nat → Prop
  | var i, f => i ≠ f
  | app u v, f => u.Fresh f ∧ v.Fresh f
  | lam u, f => u.Fresh (f + 1)

/-- A “λ-terme clos” (§3.1) has no free variable. -/
def Closed (t : Term) : Prop := ∀ f, t.Fresh f

/-- Extend a renaming past one binder, fixing the newly bound index (§2.1, notation 5). -/
def upRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

/-- Rename free variables, respecting the binders (§2.1, notation 5). -/
def rename (ρ : Nat → Nat) : Term → Term
  | var i => var (ρ i)
  | app u v => app (u.rename ρ) (v.rename ρ)
  | lam u => lam (u.rename (upRen ρ))

/-- Lift a simultaneous substitution under λ (§2.1, notation 5). Shifting the images
ensures the new binder captures none of their free variables. -/
def up (σ : Nat → Term) : Nat → Term
  | 0 => var 0
  | i + 1 => (σ i).rename Nat.succ

/-- §2.1, notation 5: “une substitution simultanée σ sur les variables libres de t après
un rénommage de ses variables liées.” -/
def subst (σ : Nat → Term) : Term → Term
  | var i => σ i
  | app u v => app (u.subst σ) (v.subst σ)
  | lam u => lam (u.subst (up σ))

/-- The substitution for contracting `(λx.u) v` (§2.1): replace index 0 by `v` and
lower the remaining indices because the binder disappears. -/
def single (v : Term) : Nat → Term
  | 0 => v
  | i + 1 => var i

/-- `u[v/x]` in the β-rule of §2.1, with `x` the innermost binder. -/
def inst (u v : Term) : Term := u.subst (single v)

end Term

open Term

/-- One β-contraction in an arbitrary context, including arguments and bodies (§2.1, 1). -/
inductive Beta : Term → Term → Prop
  | root (u v : Term) : Beta (lam u ⬝ v) (u.inst v)
  | appL {u u' : Term} (v : Term) : Beta u u' → Beta (u ⬝ v) (u' ⬝ v)
  | appR (u : Term) {v v' : Term} : Beta v v' → Beta (u ⬝ v) (u ⬝ v')
  | lam {u u' : Term} : Beta u u' → Beta (.lam u) (.lam u')

/-- §2.1, notation 1: “La β-équivalence est notée u ≃β v.” No η-rule. -/
def Conv : Term → Term → Prop := Relation.EqvGen Beta

/-- “Normaux” in §3.1 means β-normal, not just head-normal. -/
def Term.Normal (t : Term) : Prop := ∀ u, ¬ Beta t u

/-- The application part of §2.1's head redex: contract `(λx.u) v` with any number of
trailing arguments `v₁ … vₘ`. Never go under an applied λ or into an argument. -/
inductive SpineStep : Term → Term → Prop
  | root (u v : Term) : SpineStep (lam u ⬝ v) (u.inst v)
  | app {u u' : Term} (v : Term) : SpineStep u u' → SpineStep (u ⬝ v) (u' ⬝ v)

/-- §2.1, “redex de tête”: “t = λx₁...λxₙ (λxu v v₁...vₘ), le redex de tête est (λxu v)”.
Only *leading* lambdas can be stripped before descending the application spine. -/
inductive HeadStep : Term → Term → Prop
  | spine {u v : Term} : SpineStep u v → HeadStep u v
  | lam {u v : Term} : HeadStep u v → HeadStep (.lam u) (.lam v)

/-- §2.1: “La notation u ≻ v signifie que v est obtenue à partir de u après quelques pas
de réductions de tête.” Zero or more steps (in particular `u ≻ u` for head-normal `u`). -/
def HeadRed : Term → Term → Prop := Relation.ReflTransGen HeadStep

/-- §2.1, notation 3: `T` (True) is `λx.λy.x`. -/
def T : Term := lam (lam (var 1))

/-- §2.1, notation 3: `F` (False) is `λx.λy.y`. -/
def F : Term := lam (lam (var 0))

/-! ## Numeral systems (§3.1, unnumbered definitions)

> Un système numérique est une suite de λ-termes normaux clos distincts d = d₀,d₁,...,dₙ,...
> pour laquelle il existe des λ-termes clos S_d et Z_d tels que :
> (S_d dₙ) ≃β dₙ₊₁ pour tout n ∈ N
> et (Z_d d₀) ≃β T
> (Z_d dₙ₊₁) ≃β F pour tout n ∈ N
-/

/-- §3.1, “successeur pour d”. -/
def IsSuccessor (d : Nat → Term) (S : Term) : Prop :=
  S.Closed ∧ ∀ n, Conv (S ⬝ d n) (d (n + 1))

/-- §3.1, “test à zéro pour d”. -/
def IsZeroTest (d : Nat → Term) (Z : Term) : Prop :=
  Z.Closed ∧ Conv (Z ⬝ d 0) T ∧ ∀ n, Conv (Z ⬝ d (n + 1)) F

/-- §3.1, “système numérique”. The sequence, not a choice of `S` and `Z`, is the system. -/
structure IsNumeralSystem (d : Nat → Term) : Prop where
  normal : ∀ n, (d n).Normal
  closed : ∀ n, (d n).Closed
  distinct : Function.Injective d
  successor : ∃ S, IsSuccessor d S
  zeroTest : ∃ Z, IsZeroTest d Z

/-- §3.1, “prédécesseur pour d”. There is no condition at `d₀`. -/
def IsPredecessor (d : Nat → Term) (P : Term) : Prop :=
  P.Closed ∧ ∀ n, Conv (P ⬝ d (n + 1)) (d n)

/-- §3.1: “Un système numérique d is dit adéquat ssi il existe un λ-terme clos P_d tel que
(P_d dₙ₊₁) ≃β dₙ pour tout n ∈ N.” -/
def IsAdequate (d : Nat → Term) : Prop := ∃ P, IsPredecessor d P

/-- §3.1: “Soient d un système numérique et O_d un λ-terme clos. On dit que O_d est un
opérateur de mise en mémoire pour d ssi pour tout n ∈ N, il existe un λ-terme clos τₙ ≃β dₙ,
tel que, pour tout θₙ ≃β dₙ, (O_d θₙ f) ≻ (f τₙ) où f est une nouvelle variable.”

The same `τ` works for *every* presentation, even open `θ`. It need not be normal. Freshness
only needs checking against `θ`: the system, operator and representative are closed. -/
def IsStorageOperator (d : Nat → Term) (O : Term) : Prop :=
  O.Closed ∧ ∀ n, ∃ τ : Term, τ.Closed ∧ Conv τ (d n) ∧
    ∀ θ : Term, Conv θ (d n) → ∀ f : Nat, θ.Fresh f → HeadRed (O ⬝ θ ⬝ var f) (var f ⬝ τ)

/-- §3.1, “possède un opérateur de mise en mémoire”: a single operator for all `n`. -/
def HasStorageOperator (d : Nat → Term) : Prop := ∃ O, IsStorageOperator d O

/-- Unpack the system into the pairwise distinct terms and joint witnesses of §3.1. -/
theorem isNumeralSystem_iff (d : Nat → Term) : IsNumeralSystem d ↔
    (∀ n, (d n).Normal ∧ (d n).Closed) ∧ (∀ m n, m ≠ n → d m ≠ d n) ∧
    ∃ S Z : Term, S.Closed ∧ Z.Closed ∧ (∀ n, Conv (S ⬝ d n) (d (n + 1))) ∧
      Conv (Z ⬝ d 0) T ∧ ∀ n, Conv (Z ⬝ d (n + 1)) F := by
  constructor
  · rintro ⟨hn, hc, hi, ⟨S, hS, hs⟩, ⟨Z, hZ, hz⟩⟩
    exact ⟨fun n => ⟨hn n, hc n⟩, fun _ _ h e => h (hi e), S, Z, hS, hZ, hs, hz⟩
  · rintro ⟨hd, hi, S, Z, hS, hZ, hs, hz⟩
    exact ⟨fun n => (hd n).1, fun n => (hd n).2,
      fun m n e => Classical.byContradiction fun h => hi m n h e, ⟨S, hS, hs⟩, ⟨Z, hZ, hz⟩⟩

/-- The literal negation of Tronci's conjecture asks for a single counterexample. -/
theorem not_tronci_iff :
    (¬ ∀ d, IsNumeralSystem d → HasStorageOperator d → IsAdequate d) ↔
      ∃ d, IsNumeralSystem d ∧ HasStorageOperator d ∧ ¬ IsAdequate d := by
  rw [Classical.not_forall]
  simp only [Classical.not_imp]

/-! ## Substitution and freshness -/

namespace Term

/-- A fresh variable is always available, even for open presentations. -/
theorem exists_fresh (t : Term) : ∃ f, t.Fresh f := by
  suffices ∃ k, ∀ i ≥ k, t.Fresh i by
    obtain ⟨k, h⟩ := this
    exact ⟨k, h k (Nat.le_refl _)⟩
  induction t with
  | var i => exact ⟨i + 1, fun _ h => Nat.ne_of_lt h⟩
  | app u v hu hv =>
    obtain ⟨j, hj⟩ := hu
    obtain ⟨k, hk⟩ := hv
    exact ⟨max j k, fun i hi => ⟨hj i (Nat.le_trans (Nat.le_max_left _ _) hi),
      hk i (Nat.le_trans (Nat.le_max_right _ _) hi)⟩⟩
  | lam u hu =>
    obtain ⟨k, hk⟩ := hu
    exact ⟨k, fun _ hi => hk _ (Nat.le_succ_of_le hi)⟩

theorem subst_eq_self (t : Term) (σ : Nat → Term) (h : ∀ i, ¬ t.Fresh i → σ i = var i) :
    t.subst σ = t := by
  induction t generalizing σ with
  | var i => exact h i (fun hi => hi rfl)
  | app u v ihu ihv =>
    exact congrArg₂ app (ihu σ fun i hi => h i fun hf => hi hf.1)
      (ihv σ fun i hi => h i fun hf => hi hf.2)
  | lam u ih =>
    apply congrArg lam
    apply ih (up σ)
    rintro (_ | i) hi
    · rfl
    · rw [up, h i hi]; rfl

theorem subst_id (t : Term) : t.subst var = t := t.subst_eq_self _ fun _ _ => rfl

theorem Closed.subst {t : Term} (ht : t.Closed) (σ : Nat → Term) : t.subst σ = t :=
  t.subst_eq_self σ fun i h => (h (ht i)).elim

theorem rename_rename (t : Term) (ρ ξ : Nat → Nat) :
    (t.rename ρ).rename ξ = t.rename (fun i => ξ (ρ i)) := by
  induction t generalizing ρ ξ with
  | var => rfl
  | app u v ihu ihv => exact congrArg₂ app (ihu _ _) (ihv _ _)
  | lam u ih =>
    simp only [rename, ih]
    congr 2
    funext i; cases i <;> rfl

theorem subst_rename (t : Term) (ρ : Nat → Nat) (σ : Nat → Term) :
    (t.rename ρ).subst σ = t.subst (fun i => σ (ρ i)) := by
  induction t generalizing ρ σ with
  | var => rfl
  | app u v ihu ihv => exact congrArg₂ app (ihu _ _) (ihv _ _)
  | lam u ih =>
    simp only [rename, subst, ih]
    congr 2
    funext i; cases i <;> rfl

theorem Closed.rename {t : Term} (ht : t.Closed) (ρ : Nat → Nat) : t.rename ρ = t :=
  (subst_id _).symm.trans ((subst_rename t ρ var).trans (ht.subst _))

/-- Removing a binder cancels the shift that protected the argument from capture. -/
theorem inst_shift (t v : Term) : (t.rename Nat.succ).inst v = t :=
  (subst_rename t Nat.succ (single v)).trans (subst_id t)

theorem rename_subst (t : Term) (σ : Nat → Term) (ρ : Nat → Nat) :
    (t.subst σ).rename ρ = t.subst (fun i => (σ i).rename ρ) := by
  induction t generalizing σ ρ with
  | var => rfl
  | app u v ihu ihv => exact congrArg₂ app (ihu _ _) (ihv _ _)
  | lam u ih =>
    simp only [rename, subst, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [up, rename_rename]; rfl

theorem subst_subst (t : Term) (σ ξ : Nat → Term) :
    (t.subst σ).subst ξ = t.subst (fun i => (σ i).subst ξ) := by
  induction t generalizing σ ξ with
  | var => rfl
  | app u v ihu ihv => exact congrArg₂ app (ihu _ _) (ihv _ _)
  | lam u ih =>
    simp only [subst, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [up, subst_rename, rename_subst]

theorem subst_inst (u v : Term) (σ : Nat → Term) :
    (u.inst v).subst σ = (u.subst (up σ)).inst (v.subst σ) := by
  simp only [inst, subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (inst_shift (σ i) _).symm

end Term

/-! ## Head reduction versus conversion -/

theorem Beta.conv {u v : Term} (h : Beta u v) : Conv u v := Relation.EqvGen.rel _ _ h

theorem Conv.refl (u : Term) : Conv u u := Relation.EqvGen.refl _

theorem Conv.symm {u v : Term} (h : Conv u v) : Conv v u := Relation.EqvGen.symm _ _ h

theorem Conv.trans {u v w : Term} (h : Conv u v) (k : Conv v w) : Conv u w :=
  Relation.EqvGen.trans _ _ _ h k

theorem Conv.map {u v : Term} (h : Conv u v) (C : Term → Term)
    (hc : ∀ {a b}, Beta a b → Beta (C a) (C b)) : Conv (C u) (C v) := by
  unfold Conv at h
  induction h with
  | rel _ _ e => exact (hc e).conv
  | refl => exact Conv.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

/-- The spine is exactly an applied redex followed by a list of untouched arguments. -/
theorem spineStep_iff {s t : Term} : SpineStep s t ↔
    ∃ (u v : Term) (args : List Term),
      s = args.foldl app (lam u ⬝ v) ∧ t = args.foldl app (u.inst v) := by
  constructor
  · intro h
    induction h with
    | root u v => exact ⟨u, v, [], rfl, rfl⟩
    | app w _ ih =>
      obtain ⟨u, v, args, rfl, rfl⟩ := ih
      exact ⟨u, v, args ++ [w], by rw [List.foldl_append]; rfl, by rw [List.foldl_append]; rfl⟩
  · rintro ⟨u, v, args, rfl, rfl⟩
    suffices ∀ a b, SpineStep a b → SpineStep (args.foldl app a) (args.foldl app b) from
      this _ _ (.root u v)
    induction args with
    | nil => exact fun _ _ h => h
    | cons w _ ih => exact fun _ _ h => ih _ _ (.app w h)

/-- The inductive head rule is exactly the shape in §2.1, with `n` leading λs and
`args.length` trailing arguments. The contraction takes place under the same `n` binders. -/
theorem headStep_iff {s t : Term} : HeadStep s t ↔
    ∃ (n : Nat) (u v : Term) (args : List Term),
      s = Nat.repeat lam n (args.foldl app (lam u ⬝ v)) ∧
      t = Nat.repeat lam n (args.foldl app (u.inst v)) := by
  constructor
  · intro h
    induction h with
    | spine e => exact ⟨0, spineStep_iff.mp e⟩
    | lam _ ih =>
      obtain ⟨n, u, v, args, rfl, rfl⟩ := ih
      exact ⟨n + 1, u, v, args, rfl, rfl⟩
  · rintro ⟨n, u, v, args, rfl, rfl⟩
    induction n with
    | zero => exact .spine (spineStep_iff.mpr ⟨u, v, args, rfl, rfl⟩)
    | succ _ ih => exact .lam ih

theorem SpineStep.beta {u v : Term} (h : SpineStep u v) : Beta u v := by
  induction h with
  | root => exact .root _ _
  | app _ _ ih => exact .appL _ ih

theorem HeadStep.beta {u v : Term} (h : HeadStep u v) : Beta u v := by
  induction h with
  | spine e => exact e.beta
  | lam _ ih => exact .lam ih

theorem HeadRed.conv {u v : Term} (h : HeadRed u v) : Conv u v :=
  Relation.reflTransGen_le_eqvGen Beta _ _
    (Relation.ReflTransGen.mono (fun _ _ e => HeadStep.beta e) u v h)

theorem SpineStep.headRed {u v : Term} (h : SpineStep u v) : HeadRed u v :=
  Relation.ReflTransGen.single (HeadStep.spine h)

theorem HeadRed.trans {u v w : Term} (h : HeadRed u v) (k : HeadRed v w) : HeadRed u w :=
  Relation.ReflTransGen.trans h k

theorem SpineStep.subst {u v : Term} (h : SpineStep u v) (σ : Nat → Term) :
    SpineStep (u.subst σ) (v.subst σ) := by
  induction h with
  | root => rw [subst_inst]; exact .root _ _
  | app _ _ ih => exact .app _ ih

theorem HeadStep.subst {u v : Term} (h : HeadStep u v) (σ : Nat → Term) :
    HeadStep (u.subst σ) (v.subst σ) := by
  induction h generalizing σ with
  | spine e => exact .spine (e.subst σ)
  | lam _ ih => exact .lam (ih (up σ))

/-- Nour, Theorem 1(2): simultaneous substitution preserves head reduction. -/
theorem HeadRed.subst {u v : Term} (h : HeadRed u v) (σ : Nat → Term) :
    HeadRed (u.subst σ) (v.subst σ) :=
  Relation.ReflTransGen.lift (p := HeadStep) (Term.subst σ)
    (fun _ _ e => HeadStep.subst e σ) u v h

/-- The fresh-variable test in §3.1 is equivalent to the arbitrary continuation formulation
explained in §1. No uniform choice of a fresh name across all `θ` is needed. -/
theorem isStorageOperator_iff (d : Nat → Term) (O : Term) : IsStorageOperator d O ↔
    O.Closed ∧ ∀ n, ∃ τ : Term, τ.Closed ∧ Conv τ (d n) ∧
      ∀ θ : Term, Conv θ (d n) → ∀ K : Term, HeadRed (O ⬝ θ ⬝ K) (K ⬝ τ) := by
  constructor
  · rintro ⟨hO, h⟩
    refine ⟨hO, fun n => ?_⟩
    obtain ⟨τ, ht, he, hr⟩ := h n
    refine ⟨τ, ht, he, fun θ hθ K => ?_⟩
    obtain ⟨f, hf⟩ := θ.exists_fresh
    let σ := fun i => if i = f then K else var i
    have fixθ : θ.subst σ = θ := by
      apply subst_eq_self
      intro i hi
      exact ite_eq_right (fun e : i = f => hi (e.symm ▸ hf))
    have key : σ f = K := ite_eq_left (Eq.refl f)
    simpa only [Term.subst, hO.subst σ, ht.subst σ, fixθ, key] using (hr θ hθ f hf).subst σ
  · rintro ⟨hO, h⟩
    refine ⟨hO, fun n => ?_⟩
    obtain ⟨τ, ht, he, hr⟩ := h n
    exact ⟨τ, ht, he, fun θ hθ f _ => hr θ hθ (var f)⟩

/-! ## Sanity check: β-conversion distinguishes normal forms

In particular the two answers of the zero test must not be convertible. We use the
parallel reduction proof of Church–Rosser (M. Takahashi, *Parallel Reductions in
λ-Calculus*, Information and Computation 118 (1995), 120–127). Parallel steps are only
an auxiliary relation for this proof; they do not occur in the targets.
-/

/-- Parallel β-contraction: reduce subterms in parallel, optionally contracting a root
redex as well. This is for full β-equivalence (§2.1, notation 1), not head reduction. -/
inductive Parallel : Term → Term → Prop
  | var (i : Nat) : Parallel (.var i) (.var i)
  | lam {u u' : Term} : Parallel u u' → Parallel (.lam u) (.lam u')
  | app {u u' v v' : Term} : Parallel u u' → Parallel v v' → Parallel (u ⬝ v) (u' ⬝ v')
  | root {u u' v v' : Term} : Parallel u u' → Parallel v v' →
      Parallel (.lam u ⬝ v) (u'.inst v')

theorem Parallel.refl (t : Term) : Parallel t t := by
  induction t with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | app _ _ ih ik => exact .app ih ik

theorem Beta.parallel {s t : Term} (h : Beta s t) : Parallel s t := by
  induction h with
  | root => exact .root (.refl _) (.refl _)
  | lam _ ih => exact .lam ih
  | appL _ _ ih => exact .app ih (.refl _)
  | appR _ _ ih => exact .app (.refl _) ih

theorem Term.rename_inst (u v : Term) (ρ : Nat → Nat) :
    (u.inst v).rename ρ = (u.rename (upRen ρ)).inst (v.rename ρ) := by
  simp only [inst, rename_subst, subst_rename]
  congr 1
  funext i; cases i <;> rfl

theorem Parallel.rename {s t : Term} (h : Parallel s t) (ρ : Nat → Nat) :
    Parallel (s.rename ρ) (t.rename ρ) := by
  induction h generalizing ρ with
  | var => exact .var _
  | lam _ ih => exact .lam (ih (upRen ρ))
  | app _ _ ih ik => exact .app (ih ρ) (ik ρ)
  | root _ _ ih ik => rw [rename_inst]; exact .root (ih (upRen ρ)) (ik ρ)

theorem Parallel.subst {s t : Term} (h : Parallel s t) {σ ξ : Nat → Term}
    (e : ∀ i, Parallel (σ i) (ξ i)) : Parallel (s.subst σ) (t.subst ξ) := by
  have lift {σ ξ : Nat → Term} (k : ∀ i, Parallel (σ i) (ξ i)) :
      ∀ i, Parallel (up σ i) (up ξ i)
    | 0 => .var 0
    | i + 1 => (k i).rename Nat.succ
  induction h generalizing σ ξ with
  | var => exact e _
  | lam _ ih => exact .lam (ih (lift e))
  | app _ _ ih ik => exact .app (ih e) (ik e)
  | root _ _ ih ik => rw [subst_inst]; exact .root (ih (lift e)) (ik e)

/-- Takahashi's complete development `t*`: contract exactly the redexes present in `t`. -/
def Term.develop : Term → Term
  | var i => var i
  | lam u => lam u.develop
  | app (lam u) v => u.develop.inst v.develop
  | app u v => u.develop ⬝ v.develop

theorem Parallel.triangle {s t : Term} (h : Parallel s t) : Parallel t s.develop := by
  induction h with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | @app u _ _ _ h _ ih ik =>
    cases u with
    | var | app => exact .app ih ik
    | lam =>
      cases h
      cases ih with | lam e => exact .root e ik
  | root _ _ ih ik =>
    apply ih.subst (σ := single _) (ξ := single _)
    rintro (_ | i)
    · exact ik
    · exact .var i

theorem Parallel.steps {s t : Term} (h : Parallel s t) : Relation.ReflTransGen Beta s t := by
  have apps {a b c d} (e : Relation.ReflTransGen Beta a b) (f : Relation.ReflTransGen Beta c d) :
      Relation.ReflTransGen Beta (a ⬝ c) (b ⬝ d) :=
    (Relation.ReflTransGen.lift (p := Beta) (· ⬝ c) (fun _ _ => Beta.appL c) _ _ e).trans
      (Relation.ReflTransGen.lift (p := Beta) (Term.app b) (fun _ _ => Beta.appR b) _ _ f)
  have lams := Relation.ReflTransGen.lift (p := Beta) Term.lam (fun _ _ => Beta.lam)
  induction h with
  | var => exact .refl
  | lam _ ih => exact lams _ _ ih
  | app _ _ ih ik => exact apps ih ik
  | root _ _ ih ik => exact (apps (lams _ _ ih) ik).tail (.root _ _)

/-- Church–Rosser for the β-equivalence used in §3.1. -/
theorem Conv.join {s t : Term} (h : Conv s t) : Relation.Join (Relation.ReflTransGen Beta) s t := by
  have eqv : Equivalence (Relation.Join (Relation.ReflTransGen Parallel)) :=
    Relation.equivalence_join_reflTransGen fun a _ _ e f =>
      ⟨a.develop, .single e.triangle, .single f.triangle⟩
  have j : Relation.Join (Relation.ReflTransGen Parallel) s t := by
    unfold Conv at h
    induction h with
    | rel _ v e => exact ⟨v, .single e.parallel, .refl⟩
    | refl => exact eqv.refl _
    | symm _ _ _ ih => exact eqv.symm ih
    | trans _ _ _ _ _ ih ik => exact eqv.trans ih ik
  have seq : Relation.ReflTransGen Parallel ≤ Relation.ReflTransGen Beta :=
    Relation.reflTransGen_le_of_le fun _ _ e => e.steps
  obtain ⟨u, hs, ht⟩ := j
  exact ⟨u, seq _ _ hs, seq _ _ ht⟩

theorem Conv.eq_of_normal {s t : Term} (h : Conv s t) (hs : s.Normal) (ht : t.Normal) : s = t := by
  obtain ⟨u, e, f⟩ := h.join
  exact ((Relation.reflTransGen_iff_eq hs).mp e).symm.trans ((Relation.reflTransGen_iff_eq ht).mp f)

/-- The two possible answers of a zero test are genuinely different modulo β. -/
theorem not_conv_T_F : ¬ Conv T F := by
  have normal (i : Nat) : (lam (lam (var i))).Normal := by
    intro _ h
    cases h with | lam h => cases h with | lam h => cases h
  intro e
  have h : T = F := e.eq_of_normal (normal 1) (normal 0)
  contradiction

/-- Distinct normal numerals cannot even have a common β-equivalent presentation. -/
theorem IsNumeralSystem.conv_iff {d : Nat → Term} (hd : IsNumeralSystem d) (m n : Nat) :
    Conv (d m) (d n) ↔ m = n :=
  ⟨fun h => hd.distinct (h.eq_of_normal (hd.normal m) (hd.normal n)),
   fun h => h ▸ Conv.refl _⟩

/-! ## Sanity check: passing an input through is not storage -/

theorem SpineStep.deterministic {t u v : Term} (h : SpineStep t u) (k : SpineStep t v) :
    u = v := by
  induction h generalizing v with
  | root =>
    cases k with
    | root => rfl
    | app _ e => cases e
  | app _ e ih =>
    cases k with
    | root => cases e
    | app _ e' => rw [ih e']

theorem HeadStep.deterministic {t u v : Term} (h : HeadStep t u) (k : HeadStep t v) :
    u = v := by
  induction h generalizing v with
  | spine e =>
    cases k with
    | spine e' => exact e.deterministic e'
    | lam => cases e
  | lam _ ih =>
    cases k with
    | spine e => cases e
    | lam e => rw [ih e]

/-- No head reduction inside `f u`, even if `u` has a β-redex (§2.1). -/
theorem headRed_var_app_iff {f : Nat} {u v : Term} :
    HeadRed (var f ⬝ u) v ↔ v = var f ⬝ u := by
  apply Relation.reflTransGen_iff_eq
  intro _ h
  cases h with
  | spine e => cases e with
    | app _ e' => cases e'

/-- The output observed by the storage test is unique as syntax, not just up to β. -/
theorem HeadRed.output_unique {t u v : Term} {f : Nat}
    (h : HeadRed t (var f ⬝ u)) (k : HeadRed t (var f ⬝ v)) : u = v := by
  rcases Relation.ReflTransGen.total_of_right_unique (r := HeadStep)
    (fun _ _ _ e e' => HeadStep.deterministic e e') h k with e | e
  · exact (app.inj (headRed_var_app_iff.mp e).symm).2
  · exact (app.inj (headRed_var_app_iff.mp e)).2

/-- A §3.1 presentation need not be closed: `(λx.t) y ≃β t` for closed `t`. -/
theorem exists_open_presentation {t : Term} (ht : t.Closed) : ∃ θ, ¬ θ.Closed ∧ Conv θ t := by
  refine ⟨lam t ⬝ var 0, fun h => (h 0).2 rfl, ?_⟩
  simpa only [inst, ht.subst] using (Beta.root t (var 0)).conv

/-- A candidate for the §3.1 test: `λx.λf.f x` just hands `θ` to the continuation. -/
def passThrough : Term := lam (lam (var 0 ⬝ var 1))

theorem passThrough_headRed (θ K : Term) : HeadRed (passThrough ⬝ θ ⬝ K) (K ⬝ θ) := by
  have h := (SpineStep.app K (.root (lam (var 0 ⬝ var 1)) θ)).headRed.trans
    (SpineStep.root (var 0 ⬝ θ.rename Nat.succ) K).headRed
  change HeadRed _ (K ⬝ (θ.rename Nat.succ).inst K) at h
  rwa [inst_shift] at h

/-- If `≻` were replaced by `≃β`, this closed candidate would work with `τₙ = dₙ`. -/
theorem passThrough_conv : passThrough.Closed ∧ ∀ θ t K : Term, Conv θ t →
    Conv (passThrough ⬝ θ ⬝ K) (K ⬝ t) := by
  refine ⟨fun i => ?_, fun θ t K h => (passThrough_headRed θ K).conv.trans
    (h.map (app K) (Beta.appR K))⟩
  simp [passThrough, Fresh]

/-- But an open presentation reaches `f θ`, which cannot be the required `f τₙ`. -/
theorem not_storage_passThrough {d : Nat → Term} (hd : IsNumeralSystem d) :
    ¬ IsStorageOperator d passThrough := by
  intro h
  obtain ⟨θ, hopen, hθ⟩ := exists_open_presentation (hd.closed 0)
  obtain ⟨f, hf⟩ := θ.exists_fresh
  obtain ⟨τ, ht, _, hr⟩ := h.2 0
  have e := (passThrough_headRed θ (var f)).output_unique (hr θ hθ f hf)
  exact hopen (e.symm ▸ ht)

/-! ## Sanity check: the Church system (§2.1, notation 4; §3.1, example 1) -/

/-- §2.1, notation 4: `(s⁰ z) = z` and `(sⁿ⁺¹ z) = s (sⁿ z)`. This builds syntax;
it does not normalize any application. -/
def iter (s z : Term) : Nat → Term
  | 0 => z
  | n + 1 => s ⬝ iter s z n

/-- The representatives used in the proof of Theorem 8 really are closed and convertible
to the right numerals. This alone says nothing about producing them by head reduction. -/
theorem IsSuccessor.iter {d : Nat → Term} {S : Term} (hs : IsSuccessor d S)
    (h₀ : (d 0).Closed) (n : Nat) :
    (iter S (d 0) n).Closed ∧ Conv (iter S (d 0) n) (d n) := by
  induction n with
  | zero => exact ⟨h₀, Conv.refl _⟩
  | succ n ih => exact ⟨fun i => ⟨hs.1 i, ih.1 i⟩,
      (ih.2.map (app S) (Beta.appR S)).trans (hs.2 n)⟩

/-- Nour's Church numeral `λx.λf.fⁿ x` (§2.1, notation 4), base argument first. -/
def church (n : Nat) : Term := lam (lam (iter (var 0) (var 1) n))

/-- Church successor (§3.1, example 1). With the base-first convention of §2.1 the body
is `f (n x f)`, not `f (n f x)` as printed in the arXiv example. -/
def churchSucc : Term := lam (lam (lam (var 0 ⬝ (var 2 ⬝ var 1 ⬝ var 0))))

/-- §3.1, example 1: `λn.n T (λx.F)`. -/
def churchZeroTest : Term := lam (var 0 ⬝ T ⬝ lam F)

theorem church_closed (n : Nat) : (church n).Closed := by
  intro i
  change (iter (var 0) (var 1) n).Fresh (i + 1 + 1)
  induction n with
  | zero => simp [iter, Fresh]
  | succ _ ih => exact ⟨Nat.zero_ne_add_one _, ih⟩

theorem church_normal (n : Nat) : (church n).Normal := by
  suffices (iter (var 0) (var 1) n).Normal by
    intro u h
    cases h with | lam h => cases h with | lam h => exact this _ h
  induction n with
  | zero => intro _ h; cases h
  | succ n ih =>
    intro _ h
    cases h with
    | appL _ e => cases e
    | appR _ e => exact ih _ e

theorem church_injective : Function.Injective church := by
  intro m n e
  have h := lam.inj (lam.inj e)
  clear e
  induction m generalizing n with
  | zero => cases n <;> simp_all [iter]
  | succ m ih =>
    cases n with
    | zero => contradiction
    | succ n => exact congrArg Nat.succ (ih (app.inj h).2)

theorem subst_iter (s z : Term) (n : Nat) (σ : Nat → Term) :
    (iter s z n).subst σ = iter (s.subst σ) (z.subst σ) n := by
  induction n <;> simp_all [iter, subst]

/-- Church iteration works for arbitrary, possibly open, arguments. -/
theorem church_headRed (n : Nat) (z s : Term) :
    HeadRed (church n ⬝ z ⬝ s) (iter s z n) := by
  have h := (SpineStep.app s (.root (lam (iter (var 0) (var 1) n)) z)).headRed
  change HeadRed _ (lam ((iter (var 0) (var 1) n).subst (up (single z))) ⬝ s) at h
  rw [subst_iter] at h
  have k := (SpineStep.root (iter (var 0) (z.rename Nat.succ) n) s).headRed
  rw [inst, subst_iter] at k
  change HeadRed _ (iter s ((z.rename Nat.succ).inst s) n) at k
  rw [inst_shift] at k
  exact h.trans k

theorem church_successor : IsSuccessor church churchSucc := by
  refine ⟨by simp [churchSucc, Closed, Fresh], fun n => ?_⟩
  have h := (Beta.root (lam (lam (var 0 ⬝ (var 2 ⬝ var 1 ⬝ var 0)))) (church n)).conv
  simp only [inst, subst, up, single, (church_closed n).rename] at h
  exact h.trans ((church_headRed n (var 1) (var 0)).conv.map
    (fun t => lam (lam (var 0 ⬝ t))) (fun e => .lam (.lam (.appR _ e))))

theorem church_zeroTest : IsZeroTest church churchZeroTest := by
  have run (n : Nat) : HeadRed (churchZeroTest ⬝ church n) (iter (lam F) T n) :=
    (SpineStep.root (var 0 ⬝ T ⬝ lam F) (church n)).headRed.trans (church_headRed n T (lam F))
  refine ⟨by simp [churchZeroTest, T, F, Closed, Fresh], (run 0).conv, fun n => ?_⟩
  exact ((run (n + 1)).trans (SpineStep.root F (iter (lam F) T n)).headRed).conv

/-- Nonvacuity of the common hypothesis of the three targets (§3.1, example 1). -/
theorem church_numeralSystem : IsNumeralSystem church :=
  ⟨church_normal, church_closed, church_injective, ⟨_, church_successor⟩, ⟨_, church_zeroTest⟩⟩

end Tronci
