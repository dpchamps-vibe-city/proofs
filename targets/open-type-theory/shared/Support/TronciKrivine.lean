import Support.Tronci

/-!
# Tronci's conjecture with Krivine storage

Karim Nour, *Une réponse négative à la conjecture de E. Tronci pour les systèmes numériques
typés*, RAIRO 31(6) (1997), §3.1, remark before Theorem 8 and conjecture after it
(<https://arxiv.org/html/0905.0574#S3.SS1>; formulas transcribed in Unicode):

> Remarque : J.-L. Krivine autorise, dans sa définition des opérateurs de mise en mémoire,
> le λ-terme τₙ de contenir des variables libres qui peuvent être remplacées par des λ-termes
> qui ne dépendent que de θₙ. Avec cette définition on garde aussi tous les résultats de ce papier.

> Conjecture Un système numérique est adéquat s’il possède un opérateur de mise en mémoire.

Nour, *On Storage Operators*, <https://arxiv.org/html/0905.1099#S3>, §3:

> Definition (final) : A closed λ-term T is called a storage operator for Church integers iff
> for every n ∈ 𝐍, there is a λ-term τₙ ≃β n̲, such that for every θₙ ≃β n̲, there is a
> substitution σ, such that (T)θₙ f ≻ (f)σ(τₙ) (where f is a new variable).

§4 extends this pointwise to sets of closed normal terms. §5: “The storage operators given
in this paper up to now give as results closed λ-terms. This kind of storage operators is
called proper storage operators.” We retain `IsStorageOperator` from `Support.Tronci` for
that closed-τ definition. The proper case has been proved in this project. Proper implies
Krivine (hence the converse to the conjecture still follows from Theorem 8); **open** here
is whether Krivine storage suffices for adequacy in the pure calculus.

**The images of σ may contain f.** In the paragraph immediately after “Definition (final)”,
Nour gives the residual substitution for an arbitrary function F as “σ′ = γ ∘ σ” with
“γ(f) = F” and γ the identity elsewhere. “The computation has been decomposed into two
parts, the first being independent of F.” Thus θ determines terms with a formal parameter,
not a new choice of terms on inspecting F. Requiring f-free images would also contradict
§4, Theorem 4.2(1) (invariance under β-equivalence): `Krivine.churchStore_expands_proper`
and `Krivine.churchStore_requires_f` exhibit a one-step β-expansion of a proper operator
that forces f into a used image even at zero.
-/

namespace Tronci
open Term

/-- Nour, *On Storage Operators* §§3–4, “Definition (final)”. One template per index,
convertible *before* substitution. Presentations can be open. The test variable is new
for both the presentation and the template; the operator is closed. -/
def IsKrivineStorageOperator (d : Nat → Term) (O : Term) : Prop :=
  O.Closed ∧ ∀ n, ∃ τ : Term, Conv τ (d n) ∧
    ∀ θ : Term, Conv θ (d n) → ∀ f : Nat, θ.Fresh f → τ.Fresh f →
      ∃ σ : Nat → Term, HeadRed (O ⬝ θ ⬝ var f) (var f ⬝ τ.subst σ)

/-- “Possède un opérateur” (Nour 1997 §3.1): one closed operator for the whole family. -/
def HasKrivineStorageOperator (d : Nat → Term) : Prop := ∃ O, IsKrivineStorageOperator d O

theorem not_tronci_krivine_iff :
    (¬ ∀ d, IsNumeralSystem d → HasKrivineStorageOperator d → IsAdequate d) ↔
      ∃ d, IsNumeralSystem d ∧ HasKrivineStorageOperator d ∧ ¬ IsAdequate d := by
  rw [Classical.not_forall]
  simp only [Classical.not_imp]

/-- The same operator and representatives work: use the identity substitution. -/
theorem IsStorageOperator.krivine {d : Nat → Term} {O : Term} (h : IsStorageOperator d O) :
    IsKrivineStorageOperator d O := by
  refine ⟨h.1, fun n => ?_⟩
  obtain ⟨τ, _, he, hr⟩ := h.2 n
  refine ⟨τ, he, fun θ hθ f hf _ => ⟨var, ?_⟩⟩
  rw [subst_id]
  exact hr θ hθ f hf

theorem HasStorageOperator.krivine {d : Nat → Term} (h : HasStorageOperator d) :
    HasKrivineStorageOperator d := by
  obtain ⟨O, hO⟩ := h
  exact ⟨O, hO.krivine⟩

/-- §3, the calculation `σ′ = γ ∘ σ`. A *single* fresh run suffices. Abstract `f` as
index zero in each image, shifting all other variables, so `inst K` plugs in `K` without
capture. The resulting substitution of contexts is chosen before the continuation. -/
theorem HeadRed.krivine_continuations {O θ τ : Term} {f : Nat} {σ : Nat → Term}
    (run : HeadRed (O ⬝ θ ⬝ var f) (var f ⬝ τ.subst σ)) (hO : O.Closed) (hf : θ.Fresh f) :
    ∃ u : Nat → Term, ∀ K : Term,
      HeadRed (O ⬝ θ ⬝ K) (K ⬝ τ.subst (fun i => (u i).inst K)) := by
  let abstractF := fun j => if j = f then var 0 else var (j + 1)
  refine ⟨fun i => (σ i).subst abstractF, fun K => ?_⟩
  let γ := fun j => (abstractF j).inst K
  have plug : γ f = K := by simp [γ, abstractF, inst, Term.subst, single]
  have fixθ : θ.subst γ = θ := by
    apply subst_eq_self
    intro j hj
    have ne : j ≠ f := fun e => hj (e.symm ▸ hf)
    simp [γ, abstractF, ne, inst, Term.subst, single]
  have h := run.subst γ
  simp only [Term.subst, hO.subst, fixθ, plug, subst_subst] at h
  simp only [inst, subst_subst]
  exact h

/-- “Ne dépendent que de θₙ”: equivalently, for each presentation there is one family of
terms with a continuation slot, valid for *all* continuations. In particular neither the
choice of fresh name nor a clash with a template variable affects the test. -/
theorem isKrivineStorageOperator_iff (d : Nat → Term) (O : Term) :
    IsKrivineStorageOperator d O ↔
    O.Closed ∧ ∀ n, ∃ τ : Term, Conv τ (d n) ∧
      ∀ θ : Term, Conv θ (d n) → ∃ u : Nat → Term, ∀ K : Term,
        HeadRed (O ⬝ θ ⬝ K) (K ⬝ τ.subst (fun i => (u i).inst K)) := by
  constructor
  · rintro ⟨hO, h⟩
    refine ⟨hO, fun n => ?_⟩
    obtain ⟨τ, he, hr⟩ := h n
    refine ⟨τ, he, fun θ hθ => ?_⟩
    obtain ⟨f, hf⟩ := (θ ⬝ τ).exists_fresh
    obtain ⟨_, run⟩ := hr θ hθ f hf.1 hf.2
    exact run.krivine_continuations hO hf.1
  · rintro ⟨hO, h⟩
    refine ⟨hO, fun n => ?_⟩
    obtain ⟨τ, he, hr⟩ := h n
    refine ⟨τ, he, fun θ hθ f _ _ => ?_⟩
    obtain ⟨u, run⟩ := hr θ hθ
    exact ⟨fun i => (u i).inst (var f), run (var f)⟩

/-- The pass-through term from §5 still fails. Zero and a redex presenting it have different
outer constructors, so the only possible common template would be a lone variable. -/
theorem not_krivine_passThrough : ¬ IsKrivineStorageOperator church passThrough := by
  intro h
  obtain ⟨τ, he, hr⟩ := h.2 0
  obtain ⟨f, hf⟩ := τ.exists_fresh
  have instanceOf (θ : Term) (hc : θ.Closed) (hθ : Conv θ (church 0)) :
      ∃ σ, θ = τ.subst σ := by
    obtain ⟨σ, run⟩ := hr θ hθ f (hc f) hf
    exact ⟨σ, (passThrough_headRed θ (var f)).output_unique run⟩
  obtain ⟨_, e⟩ := instanceOf (church 0) (church_closed 0) (.refl _)
  obtain ⟨_, e'⟩ := instanceOf (lam (church 0) ⬝ church 0)
    (fun i => ⟨church_closed 0 (i + 1), church_closed 0 i⟩) (Beta.root _ _).conv
  cases τ with
  | var i => cases he.eq_of_normal (by intro _ b; cases b) (church_normal 0)
  | app => cases e
  | lam => cases e'

/-! ## A non-proper Church operator

We modify Nour's `λn f. n f J 0̲` (§3.1 example; the construction of *On Storage Operators*
§3, T₂, with `churchSucc` for successor) by replacing the seed with `(λ_.0̲) (n f)`.
Head reduction builds successors around the seed **without contracting it**. This proves
the pure existence assertion underlying §5, Theorem 5.3, not the AF2 typing claim.

The private factorization and accumulator proofs are adapted from this project's
`shared/Proofs/Tronci/Submission/{Standard,Church}.lean`; the freshness argument below
adapts `Basic.lean` there to consider only used variables. There is no dependency on a
submission. Factorization matters: the input need only be convertible to a Church numeral.
-/

namespace Krivine
open Relation

/-- Weak-head part of §2's head reduction; these steps lift through application. -/
private abbrev Steps := ReflTransGen SpineStep

private theorem left {a b : Term} (e : Steps a b) (v : Term) : Steps (a ⬝ v) (b ⬝ v) :=
  ReflTransGen.lift (p := SpineStep) (· ⬝ v) (fun _ _ => SpineStep.app _) _ _ e

private theorem sub {a b : Term} (e : Steps a b) (σ : Nat → Term) :
    Steps (a.subst σ) (b.subst σ) :=
  ReflTransGen.lift (p := SpineStep) (Term.subst σ) (fun _ _ h => h.subst σ) _ _ e

/-- Factor β-reduction into spine steps followed by reduction in the exposed subterms
(cf. Nour §4's decomposition of Church presentations). -/
private inductive Std : Term → Term → Prop
  | var {t i} : Steps t (.var i) → Std t (.var i)
  | lam {t s u} : Steps t (.lam s) → Std s u → Std t (.lam u)
  | app {t a b u v} : Steps t (a ⬝ b) → Std a u → Std b v → Std t (u ⬝ v)

namespace Std
variable {s t u v : Term}

private theorem refl (t : Term) : Std t t := by
  induction t with
  | var => exact .var .refl
  | lam _ ih => exact .lam .refl ih
  | app _ _ ih ik => exact .app .refl ih ik

private theorem pre (e : Steps s t) (h : Std t u) : Std s u := by
  cases h with
  | var a => exact .var (e.trans a)
  | lam a b => exact .lam (e.trans a) b
  | app a b c => exact .app (e.trans a) b c

private theorem ren (h : Std s t) (ρ : Nat → Nat) : Std (s.rename ρ) (t.rename ρ) := by
  have lift {a b : Term} (e : Steps a b) (ξ : Nat → Nat) : Steps (a.rename ξ) (b.rename ξ) := by
    simpa only [← subst_rename, subst_id] using sub e (fun i => Term.var (ξ i))
  induction h generalizing ρ with
  | var a => exact .var (lift a ρ)
  | lam a _ ih => exact .lam (lift a ρ) (ih _)
  | app a _ _ ih ik => exact .app (lift a ρ) (ih _) (ik _)

private theorem substBoth (h : Std s t) {σ ξ : Nat → Term} (e : ∀ i, Std (σ i) (ξ i)) :
    Std (s.subst σ) (t.subst ξ) := by
  induction h generalizing σ ξ with
  | var a => exact pre (sub a σ) (e _)
  | app a _ _ ih ik => exact .app (sub a σ) (ih e) (ik e)
  | lam a _ ih =>
    apply Std.lam (sub a σ)
    apply ih (σ := up σ) (ξ := up ξ)
    rintro (_ | i)
    · exact .var .refl
    · exact (e i).ren Nat.succ

private theorem instBoth (h : Std s t) (k : Std u v) : Std (s.inst u) (t.inst v) := by
  apply h.substBoth (σ := single u) (ξ := single v)
  rintro (_ | i)
  · exact k
  · exact .var .refl

private theorem tail (h : Std s t) (a : Beta t u) : Std s u := by
  induction a generalizing s with
  | root =>
    cases h with | app e l r =>
      cases l with | lam k m => exact pre ((e.trans (left k _)).tail (.root _ _)) (m.instBoth r)
  | lam _ ih => cases h with | lam e k => exact .lam e (ih k)
  | appL _ _ ih => cases h with | app e k m => exact .app e (ih k) m
  | appR _ _ ih => cases h with | app e k m => exact .app e k (ih m)

private theorem of_conv (e : Conv s t) (h : t.Normal) : Std s t := by
  obtain ⟨u, a, b⟩ := e.join
  have eq := (reflTransGen_iff_eq h).mp b
  subst u
  clear e h b
  induction a with
  | refl => exact refl _
  | tail _ k ih => exact ih.tail k

end Std

/-- Nour 1997 §3.1, `J = λx y. x (S y)` for the base-first Church convention. -/
private def J : Term := lam (lam (var 1 ⬝ (churchSucc ⬝ var 0)))

private theorem advance (x y : Term) : Steps (J ⬝ x ⬝ y) (x ⬝ (churchSucc ⬝ y)) := by
  have h : Steps (J ⬝ x ⬝ y) ((x.rename Nat.succ).inst y ⬝ (churchSucc ⬝ y)) :=
    .head (.app y (.root _ _)) (.single (.root _ _))
  rwa [inst_shift] at h

private theorem iter_succ (y : Term) (n : Nat) :
    iter churchSucc (churchSucc ⬝ y) n = iter churchSucc y (n + 1) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (app churchSucc) ih

/-- Each exposed `g` moves a successor onto the untouched seed `y`. -/
private theorem accumulate (σ : Nat → Term) (hg : σ 0 = J) (y : Term) (n : Nat) {t : Term}
    (h : Std t (iter (var 0) (var 1) n)) :
    Steps (t.subst σ ⬝ y) (σ 1 ⬝ iter churchSucc y n) := by
  induction n generalizing t y with
  | zero =>
    rw [iter] at h
    cases h with | var e => exact left (sub e σ) y
  | succ n ih =>
    rw [iter] at h
    cases h with | app e l r =>
      cases l with | var k =>
        have start := sub e σ
        rw [subst] at start
        have next := sub k σ
        rw [subst, hg] at next
        rw [← iter_succ]
        exact (left start y).trans ((left (left next _) y).trans ((advance _ _).trans (ih _ r)))

private theorem read_church {θ : Term} {n : Nat} (hθ : Conv θ (church n)) (f : Nat) (y : Term) :
    Steps (θ ⬝ var f ⬝ J ⬝ y) (var f ⬝ iter churchSucc y n) := by
  cases Std.of_conv hθ (church_normal n) with | lam a h =>
    cases h with | lam k rest =>
      have next := sub k (single (var f))
      rw [subst] at next
      have expose := ((left (left a (var f)) J).tail (.app J (.root _ _))).trans
        ((left next J).tail (.root _ _))
      rw [inst, subst_subst] at expose
      exact (left expose y).trans (accumulate _ rfl y n rest)

/-- A β-expansion of the §3.1 Church operator: `λn f. n f J ((λ_.0̲) (n f))`. -/
def churchStore : Term :=
  lam (lam (var 1 ⬝ var 0 ⬝ J ⬝ (lam (church 0) ⬝ (var 1 ⬝ var 0))))

theorem churchStore_run {θ : Term} {n : Nat} (hθ : Conv θ (church n)) (f : Nat) :
    HeadRed (churchStore ⬝ θ ⬝ var f)
      (var f ⬝ iter churchSucc (lam (church 0) ⬝ (θ ⬝ var f)) n) := by
  have start : Steps (churchStore ⬝ θ ⬝ var f)
      ((θ.rename Nat.succ).inst (var f) ⬝ var f ⬝ J ⬝
        (lam (church 0) ⬝ ((θ.rename Nat.succ).inst (var f) ⬝ var f))) :=
    .head (.app _ (.root _ _)) (.single (.root _ _))
  rw [inst_shift] at start
  exact ReflTransGen.mono (fun _ _ e => HeadStep.spine e) _ _ (start.trans (read_church hθ f _))

theorem churchStore_krivine : IsKrivineStorageOperator church churchStore := by
  refine ⟨by simp [churchStore, J, churchSucc, church, iter, Closed, Fresh], fun n => ?_⟩
  refine ⟨iter churchSucc (lam (church 0) ⬝ var 0) n, ?_, fun θ hθ f _ _ => ?_⟩
  · induction n with
    | zero => exact (Beta.root (church 0) (var 0)).conv
    | succ n ih => exact (ih.map (app churchSucc) (Beta.appR _)).trans (church_successor.2 n)
  · refine ⟨fun _ => θ ⬝ var f, ?_⟩
    rw [subst_iter, church_successor.1.subst]
    exact churchStore_run hθ f

/-- Contract just the seed redex under the two binders. The result stores the same
closed `Sⁿ 0̲` on every presentation, as in Nour 1997 §3.1. -/
theorem churchStore_expands_proper : ∃ O, IsStorageOperator church O ∧ Beta churchStore O := by
  let O := lam (lam (var 1 ⬝ var 0 ⬝ J ⬝ church 0))
  refine ⟨O, ⟨by simp [O, J, churchSucc, church, iter, Closed, Fresh], fun n => ?_⟩,
    .lam (.lam (.appR _ (.root _ _)))⟩
  obtain ⟨hc, he⟩ := church_successor.iter (church_closed 0) n
  refine ⟨_, hc, he, fun θ hθ f _ => ?_⟩
  have start : Steps (O ⬝ θ ⬝ var f)
      ((θ.rename Nat.succ).inst (var f) ⬝ var f ⬝ J ⬝ church 0) :=
    .head (.app _ (.root _ _)) (.single (.root _ _))
  rw [inst_shift] at start
  exact ReflTransGen.mono (fun _ _ e => HeadStep.spine e) _ _ (start.trans (read_church hθ f _))

private theorem fresh_shift {t : Term} {i : Nat} (h : t.Fresh i) :
    (t.rename Nat.succ).Fresh (i + 1) := by
  suffices ∀ {j : Nat} {ρ : Nat → Nat}, (∀ x, ρ x = j → x = i) → (t.rename ρ).Fresh j from
    this (fun _ => Nat.succ.inj)
  induction t generalizing i with
  | var => exact fun e v => h (e _ v)
  | app _ _ ih ik => exact fun e => ⟨ih h.1 e, ik h.2 e⟩
  | lam _ ih =>
    intro j ρ e
    apply ih (i := i + 1) h (ρ := upRen ρ)
    rintro (_ | x) eq
    · contradiction
    · exact congrArg Nat.succ (e x (Nat.succ.inj eq))

private theorem fresh_subst {t : Term} {σ : Nat → Term} {f : Nat}
    (h : ∀ i, ¬ t.Fresh i → (σ i).Fresh f) : (t.subst σ).Fresh f := by
  induction t generalizing σ f with
  | var i => exact h i (fun hi => hi rfl)
  | app _ _ ih ik =>
    exact ⟨ih fun i hi => h i fun hf => hi hf.1, ik fun i hi => h i fun hf => hi hf.2⟩
  | lam _ ih =>
    apply ih (σ := up σ) (f := f + 1)
    rintro (_ | i) hi
    · exact Nat.zero_ne_add_one _
    · exact fresh_shift (h i hi)

/-- Even on closed zero, **every** way of expressing the delivered argument as an instance
uses an image containing `f`. This rules out the stricter f-free reading, not just one
particular choice of witness. -/
theorem churchStore_requires_f {f : Nat} {τ : Term} {σ : Nat → Term}
    (run : HeadRed (churchStore ⬝ church 0 ⬝ var f) (var f ⬝ τ.subst σ)) :
    ∃ i, ¬ τ.Fresh i ∧ ¬ (σ i).Fresh f := by
  have e := run.output_unique (churchStore_run (.refl (church 0)) f)
  apply Classical.byContradiction
  intro h
  have hf : (τ.subst σ).Fresh f := fresh_subst fun i hi =>
    Classical.byContradiction fun hn => h ⟨i, hi, hn⟩
  rw [e] at hf
  exact hf.2.2 rfl

end Krivine

/-- Strict inclusion at the level of operators, not of systems (cf. Nour §5, Theorem 5.3). -/
theorem exists_krivine_not_proper_church :
    ∃ O : Term, O.Closed ∧ IsKrivineStorageOperator church O ∧ ¬ IsStorageOperator church O := by
  refine ⟨Krivine.churchStore, Krivine.churchStore_krivine.1, Krivine.churchStore_krivine, ?_⟩
  intro h
  obtain ⟨τ, hc, _, hr⟩ := h.2 0
  have run := hr (church 0) (.refl _) 0 (church_closed 0 0)
  rw [← subst_id τ] at run
  obtain ⟨i, hi, _⟩ := Krivine.churchStore_requires_f run
  exact hi (hc i)

end Tronci
