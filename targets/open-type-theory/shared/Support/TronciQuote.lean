import Support.Tronci

/-!
# Proper storage, Church's delta and uniform quotation

These are **extensions** of catalogue #2, not questions posed as open in the literature.
The judge accepted both directions for Nour's numeral systems (`Support.Tronci`):

> Conjecture Un système numérique est adéquat s’il possède un opérateur de mise en mémoire.
> Théorème 8 Chaque système numérique adéquat possède un opérateur de mise en mémoire.

K. Nour, *Une réponse négative à la conjecture de E. Tronci pour les systèmes numériques
typés* (1997), [§3.1](https://arxiv.org/html/0905.0574#S3.SS1). We keep his proper storage
condition, in particular “il existe un λ-terme clos τₙ ≃β dₙ, tel que, pour tout θₙ ≃β dₙ,
(O_d θₙ f) ≻ (f τₙ) où f est une nouvelle variable.”

R. Statman and H. Barendregt, [*Böhm's Theorem, Church's Delta, Numeral Systems, and
Ershov Morphisms*](https://cs.ru.nl/~henk/2005.Statman-Barendregt.pdf) (2005), with formulas
transcribed in Unicode (`=` is β-conversion, `U²₁` and `U²₂` are `T` and `F`, Def. 1):

> 17. Definition. Let V be a V-set.
> (iii) Δ is a Church discriminator (or Church delta) for V if for all M, N ∈ V one has
> Δ M N = U²₁, if M = N ;
> Δ M N = U²₂, if M ≠ N .

> 9. Definition. A set X ⊆ Λ^∅ is called an adequate numeral system iff for some
> combinators O, S, Z?, P one has
> (i) X = {Sⁿ O | n ∈ ℕ}.
> (ii) P (Sⁿ⁺¹ O) = Sⁿ O.
> (iii) Z? O = U²₁ & Z? (Sⁿ⁺¹ O) = U²₂.

The three new proof targets are:
* Proper storage implies a closed discriminator, without the recursive enumerability of
  Def. 16 and Theorem 20, or any operations on the family.
* With successor, proper storage implies both predecessor and zero test in the given order.
* Proper storage is equivalent to a closed `Q` with `Q θ =β ⌜dₙ⌝` whenever `θ =β dₙ`.
  The accepted proof compares codes of the fixed `τₙ`. These can contain redexes; the new
  equation asks for the syntax of the **normal form** `dₙ`, not of `τₙ` or `θ`.
-/

namespace Tronci
open Term

/-- Just the “suite de λ-termes normaux clos distincts” of Nour §3.1, before any
operations are required. Normality is for β alone. -/
structure IsNormalFamily (d : Nat → Term) : Prop where
  normal : ∀ n, (d n).Normal
  closed : ∀ n, (d n).Closed
  distinct : Function.Injective d

theorem IsNumeralSystem.normalFamily {d : Nat → Term} (h : IsNumeralSystem d) :
    IsNormalFamily d := ⟨h.normal, h.closed, h.distinct⟩

theorem IsNormalFamily.conv_iff {d : Nat → Term} (h : IsNormalFamily d) (m n : Nat) :
    Conv (d m) (d n) ↔ m = n :=
  ⟨fun e => h.distinct (e.eq_of_normal (h.normal m) (h.normal n)), fun e => e ▸ Conv.refl _⟩

private theorem applyConv (f : Term) {x y : Term} (h : Conv x y) : Conv (f ⬝ x) (f ⬝ y) :=
  h.map (app f) (Beta.appR f)

/-! ## Church's delta and full adequacy -/

/-- Statman–Barendregt Def. 17(iii), on the indexed representatives. One combinator
must handle all pairs, not a different separator for each pair. -/
def IsDiscriminator (d : Nat → Term) (Δ : Term) : Prop :=
  Δ.Closed ∧ ∀ m n, Conv (Δ ⬝ d m ⬝ d n) (if m = n then T else F)

/-- The indexed test is precisely Def. 17(iii) on the β-closure of the range among
closed terms (Def. 10(iii)). No effectiveness assumption is needed for this equivalence. -/
theorem isDiscriminator_iff {d : Nat → Term} (hd : IsNormalFamily d) (Δ : Term) :
    IsDiscriminator d Δ ↔ Δ.Closed ∧ ∀ M N : Term, M.Closed → N.Closed →
      (∃ m, Conv M (d m)) → (∃ n, Conv N (d n)) →
        (Conv M N → Conv (Δ ⬝ M ⬝ N) T) ∧ (¬ Conv M N → Conv (Δ ⬝ M ⬝ N) F) := by
  constructor
  · rintro ⟨hc, test⟩
    refine ⟨hc, ?_⟩
    rintro M N _ _ ⟨m, hm⟩ ⟨n, hn⟩
    have eq : Conv M N ↔ m = n := by
      rw [← hd.conv_iff]
      exact ⟨fun e => hm.symm.trans (e.trans hn), fun e => hm.trans (e.trans hn.symm)⟩
    have left := (applyConv Δ hm).map (· ⬝ N) (Beta.appL N)
    have out := left.trans ((applyConv (Δ ⬝ d m) hn).trans (test m n))
    exact ⟨fun e => by rwa [ite_eq_left (eq.mp e)] at out,
      fun e => by rwa [ite_eq_right (mt eq.mpr e)] at out⟩
  · rintro ⟨hc, test⟩
    refine ⟨hc, fun m n => ?_⟩
    have h := test _ _ (hd.closed m) (hd.closed n) ⟨m, .refl _⟩ ⟨n, .refl _⟩
    by_cases e : m = n
    · rw [ite_eq_left e]; exact h.1 ((hd.conv_iff m n).mpr e)
    · rw [ite_eq_right e]; exact h.2 (mt (hd.conv_iff m n).mp e)

/-- Repeated β-classes at distinct indices would force the two answers to coincide. -/
theorem not_discriminator_of_conv {d : Nat → Term} {m n : Nat} (hne : m ≠ n)
    (he : Conv (d m) (d n)) (Δ : Term) : ¬ IsDiscriminator d Δ := by
  intro h
  have yes : Conv (Δ ⬝ d m ⬝ d m) T := by simpa using h.2 m m
  have no : Conv (Δ ⬝ d m ⬝ d n) F := by simpa [hne] using h.2 m n
  exact not_conv_T_F (yes.symm.trans ((applyConv _ he).trans no))

/-- Fixing the first argument at `d₀` gives the zero test of Def. 9(iii). -/
theorem IsDiscriminator.zeroTest {d : Nat → Term} {Δ : Term} (h : IsDiscriminator d Δ)
    (h₀ : (d 0).Closed) : IsZeroTest d (Δ ⬝ d 0) := by
  refine ⟨fun i => ⟨h.1 i, h₀ i⟩, ?_, fun n => ?_⟩
  · simpa using h.2 0 0
  · simpa using h.2 0 (n + 1)

/-- Def. 9 for the given enumeration: take `O = d₀` and identify `Sⁿ O` with `dₙ`
pointwise modulo β. There is no equation for `P O`. -/
theorem fullAdequacy_iff_iter {d : Nat → Term} (h₀ : (d 0).Closed) (S P Z : Term) :
    IsSuccessor d S ∧ IsPredecessor d P ∧ IsZeroTest d Z ↔
      S.Closed ∧ P.Closed ∧ Z.Closed ∧ (∀ n, Conv (iter S (d 0) n) (d n)) ∧
      (∀ n, Conv (P ⬝ iter S (d 0) (n + 1)) (iter S (d 0) n)) ∧
      Conv (Z ⬝ d 0) T ∧ ∀ n, Conv (Z ⬝ iter S (d 0) (n + 1)) F := by
  constructor
  · rintro ⟨hs, ⟨hp, pred⟩, hz, zero, pos⟩
    have it (n : Nat) := (hs.iter h₀ n).2
    exact ⟨hs.1, hp, hz, it,
      fun n => (applyConv P (it (n + 1))).trans ((pred n).trans (it n).symm),
      zero, fun n => (applyConv Z (it (n + 1))).trans (pos n)⟩
  · rintro ⟨hs, hp, hz, it, pred, zero, pos⟩
    exact ⟨⟨hs, fun n => (applyConv S (it n).symm).trans (it (n + 1))⟩,
      ⟨hp, fun n => (applyConv P (it (n + 1)).symm).trans ((pred n).trans (it n))⟩,
      hz, zero, fun n => (applyConv Z (it (n + 1)).symm).trans (pos n)⟩

/-! ## A fixed code for de Bruijn syntax -/

/-- Tree fold for the quotation extension. Under `λv.λa.λl`, the three variables are
handlers for variable, application and abstraction. Indices are data: use Nour's
base-first Church numerals (§2.1, notation 4), even for indices bound in the input. -/
def codeBody : Term → Term
  | var i => var 2 ⬝ church i
  | app s t => var 1 ⬝ codeBody s ⬝ codeBody t
  | lam t => var 0 ⬝ codeBody t

/-- `⌜t⌝` for the quotation extension: the Church-encoded syntax tree of `t`.
This quotes raw syntax, without trying to compute a normal form. -/
def syntaxCode (t : Term) : Term := lam (lam (lam (codeBody t)))

theorem syntaxCode_closed (t : Term) : (syntaxCode t).Closed := by
  intro f
  change (codeBody t).Fresh (f + 1 + 1 + 1)
  induction t with
  | var i => exact ⟨by simp [Fresh], church_closed i _⟩
  | app _ _ ih ik => exact ⟨⟨by simp [Fresh], ih⟩, ik⟩
  | lam _ ih => exact ⟨by simp [Fresh], ih⟩

theorem syntaxCode_normal (t : Term) : (syntaxCode t).Normal := by
  have unary (i : Nat) {u : Term} (hu : u.Normal) : (var i ⬝ u).Normal := by
    intro _ h
    cases h with
    | appL _ e => cases e
    | appR _ e => exact hu _ e
  suffices (codeBody t).Normal by
    intro _ h
    cases h with | lam h => cases h with | lam h => cases h with | lam h => exact this _ h
  induction t with
  | var i => exact unary 2 (church_normal i)
  | lam _ ih => exact unary 0 ih
  | app _ _ ih ik =>
    intro _ h
    cases h with
    | appL _ e => exact unary 1 ih _ e
    | appR _ e => exact ik _ e

theorem syntaxCode_injective : Function.Injective syntaxCode := by
  suffices Function.Injective codeBody from fun _ _ h => this (lam.inj (lam.inj (lam.inj h)))
  intro t
  induction t with
  | var i => intro u; cases u <;> simp [codeBody, church_injective.eq_iff]
  | lam t ih =>
    intro u; cases u <;> simp [codeBody]
    exact fun h => ih h
  | app s t ih ik =>
    intro u; cases u <;> simp [codeBody]
    exact fun h k => ⟨ih h, ik k⟩

/-- Even β-conversion of the codes detects *syntactic* equality of their inputs. -/
theorem syntaxCode_conv_iff {s t : Term} : Conv (syntaxCode s) (syntaxCode t) ↔ s = t :=
  ⟨fun h => syntaxCode_injective (h.eq_of_normal (syntaxCode_normal s) (syntaxCode_normal t)),
   fun h => h ▸ Conv.refl _⟩

/-- Uniform quotation in extension (c). One closed program returns the code of `dₙ`
on every presentation allowed in Nour §3.1, including open `θ`. -/
def IsQuoter (d : Nat → Term) (Q : Term) : Prop :=
  Q.Closed ∧ ∀ n θ, Conv θ (d n) → Conv (Q ⬝ θ) (syntaxCode (d n))

/-- Unlike proper storage, quotation only asks for β-conversion of the output.
Consequently testing on the chosen representatives is equivalent. -/
theorem isQuoter_iff (d : Nat → Term) (Q : Term) : IsQuoter d Q ↔
    Q.Closed ∧ ∀ n, Conv (Q ⬝ d n) (syntaxCode (d n)) :=
  ⟨fun h => ⟨h.1, fun n => h.2 n _ (.refl _)⟩,
   fun h => ⟨h.1, fun n _ e => (applyConv Q e).trans (h.2 n)⟩⟩

/-! ## Sanity checks -/

/-- Nour's example 1 in §3.1 satisfies the operation-free family hypotheses. -/
theorem church_normalFamily : IsNormalFamily church := church_numeralSystem.normalFamily

/-- Quoter for Nour's `λx.λf.fⁿ x`: iterate the application handler with left child
`var 0`, starting at `var 1`, then add the two abstraction nodes. -/
def churchQuoter : Term :=
  lam (lam (lam (lam (var 0 ⬝ (var 0 ⬝
    (var 3 ⬝ codeBody (var 1) ⬝ (var 1 ⬝ codeBody (var 0))))))))

theorem church_quoter : IsQuoter church churchQuoter := by
  apply (isQuoter_iff _ _).mpr
  refine ⟨by simp [churchQuoter, codeBody, Closed, Fresh, church, iter], fun n => ?_⟩
  let z := codeBody (var 1)
  let s := var 1 ⬝ codeBody (var 0)
  have body : codeBody (iter (var 0) (var 1) n) = iter s z n := by
    induction n with
    | zero => rfl
    | succ _ ih => rw [iter, codeBody, ih]; rfl
  change Conv _ (lam (lam (lam (var 0 ⬝ (var 0 ⬝ codeBody (iter (var 0) (var 1) n))))))
  rw [body]
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, Term.subst, up, single, (church_closed n).rename, codeBody, (church_closed _).subst]
  exact (church_headRed n z s).conv.map (fun t => lam (lam (lam (var 0 ⬝ (var 0 ⬝ t)))))
    (fun e => .lam (.lam (.lam (.appR _ (.appR _ e)))))

/-- Replacing `⌜dₙ⌝` by `⌜θ⌝` would be impossible even on one closed term's β-class. -/
theorem not_quote_raw {t : Term} (ht : t.Closed) (Q : Term) :
    ¬ ∀ θ, Conv θ t → Conv (Q ⬝ θ) (syntaxCode θ) := by
  intro h
  obtain ⟨θ, hopen, he⟩ := exists_open_presentation ht
  have eq := (h θ he).symm.trans ((applyConv Q he).trans (h t (.refl _)))
  exact hopen ((syntaxCode_conv_iff.mp eq).symm ▸ ht)

end Tronci
