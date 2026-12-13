import Support.Tronci
import Support.TronciQuote
import Support.TronciKrivine

/-!
# Separability, Church's delta and storage on normal families

R. Statman and H. Barendregt, [*Böhm's Theorem, Church's Delta, Numeral Systems, and
Ershov Morphisms*](https://cs.ru.nl/~henk/2005.Statman-Barendregt.pdf) (2005), final layout
(`sources/statman-barendregt-2005-bohm-delta-numerals.pdf`). Transcription in Unicode:
`=` on terms is β-conversion, `Λ^∅` denotes closed terms, `U²₁ = T`, `U²₂ = F` (Def. 1).

> 6. Definition. V is said to be separable if for some combinator D one has
> (i) ∀M ∈ V ∃n ∈ ℕ. DM = cₙ.
> (ii) ∀M, N ∈ V. [DM = DN ⇔ M = N].

> 9. Definition. A set X ⊆ Λ^∅ is called an adequate numeral system iff for some
> combinators O, S, Z?, P one has
> (i) X = {Sⁿ O | n ∈ ℕ}.
> (ii) P (Sⁿ⁺¹ O) = Sⁿ O.
> (iii) Z? O = U²₁ & Z? (Sⁿ⁺¹ O) = U²₂.

> 11. Lemma. V ⊆ Λ^∅ be non-empty. Then V is a V-set iff for some F ∈ Λ^∅ one
> has V = {F cₙ | n ∈ ℕ}ᵝ.

> 17. Definition. Let V be a V-set.
> (iii) Δ is a Church discriminator (or Church delta) for V if for all M, N ∈ V one has
> Δ M N = U²₁, if M = N ;
> Δ M N = U²₂, if M ≠ N .

> 20. Theorem. For V an infinite V-set the following are equivalent.
> (i) V is an adequate numeral system.
> (ii) Every V-morphism is V-representable.
> (iii) There is a Church discriminator for V.
> (iv) There is a V-morphism Φ such that
> ∀M ∈ V. Φ(M) is a V-equality test for M.
> (v) V is separable.

The calibrations concern (i), (iii), (v) for `V = betaRange d`. We restrict to families
with closed β-normal representatives, infinitely many classes by `IsNormalFamily.conv_iff`.
We take the λ-term side of Lemma 11 as our hypothesis, not RE on Gödel numbers (Defs. 10,
16). The computability bridge and Ershov morphisms are cited, not formalized.

The storage arrows are project extensions, not claims of Theorem 20. See Nour (1997)
§3.1 and *On Storage Operators* §§3–5, quoted in `Support.Tronci` and `Support.TronciKrivine`.
The project already proved proper storage iff uniform quotation (`Support.TronciQuote`
for the code), and proper implies Krivine. New goals compare existence of all three,
turn quotation into separation, and recover proper storage from delta with an enumerator.
The unrestricted converse has a separate negative target, not a literature open problem.
-/

namespace StatmanBarendregt
open Tronci Tronci.Term

/-- Def. 10(iii): β-closure of the range **among combinators**. This restriction does
not apply to the presentations tested by storage and quotation. -/
def betaRange (d : Nat → Term) (M : Term) : Prop := M.Closed ∧ ∃ n, Conv M (d n)

/-- For two closed families, equality of β-closures is exactly coverage in both directions.
There is no uniqueness or order requirement on either presentation of the set. -/
theorem betaRange_eq_iff {d e : Nat → Term} (hd : ∀ n, (d n).Closed) (he : ∀ k, (e k).Closed) :
    betaRange d = betaRange e ↔
      (∀ k, ∃ n, Conv (e k) (d n)) ∧ (∀ n, ∃ k, Conv (e k) (d n)) := by
  constructor
  · intro eq
    constructor
    · intro k
      have h : betaRange e (e k) := ⟨he k, k, .refl _⟩
      rw [← eq] at h
      exact h.2
    · intro n
      have h : betaRange d (d n) := ⟨hd n, n, .refl _⟩
      rw [eq] at h
      obtain ⟨k, hk⟩ := h.2
      exact ⟨k, hk.symm⟩
  · rintro ⟨into, onto⟩
    funext M
    apply propext
    constructor
    · rintro ⟨hc, n, hn⟩
      obtain ⟨k, hk⟩ := onto n
      exact ⟨hc, k, hn.trans hk.symm⟩
    · rintro ⟨hc, k, hk⟩
      obtain ⟨n, hn⟩ := into k
      exact ⟨hc, n, hk.trans hn⟩

/-- The existing discriminator predicate gives exactly Def. 17(iii) on this `V`. -/
theorem discriminator_iff {d : Nat → Term} (hd : IsNormalFamily d) (Δ : Term) :
    IsDiscriminator d Δ ↔ Δ.Closed ∧ ∀ M N, betaRange d M → betaRange d N →
      (Conv M N → Conv (Δ ⬝ M ⬝ N) T) ∧ (¬ Conv M N → Conv (Δ ⬝ M ⬝ N) F) := by
  rw [isDiscriminator_iff hd]
  exact ⟨fun h => ⟨h.1, fun M N hm hn => h.2 M N hm.1 hn.1 hm.2 hn.2⟩,
    fun h => ⟨h.1, fun M N cm cn hm hn => h.2 M N ⟨cm, hm⟩ ⟨cn, hn⟩⟩⟩

/-! ## The paper's argument order -/

/-- Def. 1(iv): `cₙ := λf x.fⁿ x`, step first (unlike Nour's `church`). -/
def c (n : Nat) : Term := lam (lam (iter (var 1) (var 0) n))

theorem c_closed (n : Nat) : (c n).Closed := by
  intro i
  change (iter (var 1) (var 0) n).Fresh (i + 1 + 1)
  induction n with
  | zero => simp [iter, Fresh]
  | succ _ ih => exact ⟨by simp [Fresh], ih⟩

theorem c_iter (n : Nat) (s z : Term) : Conv (c n ⬝ s ⬝ z) (iter s z n) := by
  have h := (Beta.appL z (.root (lam (iter (var 1) (var 0) n)) s)).conv
  rw [inst, subst, subst_iter] at h
  have k := (Beta.root (iter (s.rename Nat.succ) (var 0) n) z).conv
  rw [inst, subst_iter] at k
  change Conv _ (iter ((s.rename Nat.succ).inst z) z n) at k
  rw [inst_shift] at k
  exact h.trans k

/-- Exchange Def. 1(iv)'s arguments to interoperate with Nour §2.1, notation 4. -/
def flipArgs : Term := lam (lam (lam (var 2 ⬝ var 0 ⬝ var 1)))

theorem flipArgs_closed : flipArgs.Closed := by simp [flipArgs, Closed, Fresh]

private theorem flip_eq {t : Term} (ht : t.Closed) :
    Conv (flipArgs ⬝ t) (lam (lam (t ⬝ var 0 ⬝ var 1))) := by
  simpa only [flipArgs, inst, subst, up, single, ht.rename, rename] using
    (Beta.root (lam (lam (var 2 ⬝ var 0 ⬝ var 1))) t).conv

theorem flip_c (n : Nat) : Conv (flipArgs ⬝ c n) (church n) :=
  (flip_eq (c_closed n)).trans ((c_iter n (var 0) (var 1)).map
    (fun t => lam (lam t)) (fun e => .lam (.lam e)))

theorem flip_church (n : Nat) : Conv (flipArgs ⬝ church n) (c n) :=
  (flip_eq (church_closed n)).trans ((church_headRed n (var 0) (var 1)).conv.map
    (fun t => lam (lam t)) (fun e => .lam (.lam e)))

private theorem under (D : Term) {M N : Term} (h : Conv M N) : Conv (D ⬝ M) (D ⬝ N) :=
  h.map (app D) (Beta.appR D)

theorem c_conv_iff (m n : Nat) : Conv (c m) (c n) ↔ m = n :=
  ⟨fun h => (church_normalFamily.conv_iff m n).mp
    ((flip_c m).symm.trans ((under flipArgs h).trans (flip_c n))), fun e => e ▸ .refl _⟩

/-! ## Separators and enumerators -/

/-- Def. 6 on representatives: one closed `D` assigns distinct Church numerals. The
labels need not be the supplied indices, consecutive, or even exhaust the naturals. -/
def IsSeparator (d : Nat → Term) (D : Term) : Prop :=
  D.Closed ∧ ∃ label : Nat → Nat, Function.Injective label ∧ ∀ n, Conv (D ⬝ d n) (c (label n))

/-- Def. 6: “V is said to be separable if for some combinator D one has ...”. -/
def Separable (d : Nat → Term) : Prop := ∃ D, IsSeparator d D

/-- The indexed condition gives both clauses of Def. 6 on the entire β-closure, and
conversely those clauses supply an injective labelling. -/
theorem isSeparator_iff {d : Nat → Term} (hd : IsNormalFamily d) (D : Term) :
    IsSeparator d D ↔ D.Closed ∧
      (∀ M, betaRange d M → ∃ n, Conv (D ⬝ M) (c n)) ∧
      (∀ M N, betaRange d M → betaRange d N → (Conv (D ⬝ M) (D ⬝ N) ↔ Conv M N)) := by
  constructor
  · rintro ⟨hc, label, inj, out⟩
    refine ⟨hc, ?_, ?_⟩
    · rintro M ⟨_, n, hn⟩
      exact ⟨label n, (under D hn).trans (out n)⟩
    · rintro M N ⟨_, m, hm⟩ ⟨_, n, hn⟩
      refine ⟨fun eq => ?_, under D⟩
      have h := ((under D hm).trans (out m)).symm.trans (eq.trans ((under D hn).trans (out n)))
      have e := inj ((c_conv_iff _ _).mp h)
      exact hm.trans (((hd.conv_iff _ _).mpr e).trans hn.symm)
  · rintro ⟨hc, num, reflect⟩
    have mem (n) : betaRange d (d n) := ⟨hd.closed n, n, .refl _⟩
    obtain ⟨label, out⟩ := Classical.skolem.mp (fun n => num _ (mem n))
    refine ⟨hc, label, ?_, out⟩
    intro m n eq
    apply (hd.conv_iff m n).mp
    apply (reflect _ _ (mem m) (mem n)).mp
    exact (out m).trans (((c_conv_iff _ _).mpr eq).trans (out n).symm)

/-- Lemma 11, right-hand side. No junk, no omissions. Repetitions are allowed; in
particular we do not assume the given map `n ↦ d n` is programmable. -/
def IsEnumerator (d : Nat → Term) (E : Term) : Prop :=
  E.Closed ∧ (∀ k, ∃ n, Conv (E ⬝ c k) (d n)) ∧ (∀ n, ∃ k, Conv (E ⬝ c k) (d n))

/-- The λ-enumerability hypothesis of the targets, from Lemma 11, not Def. 10(i). -/
def LambdaEnumerable (d : Nat → Term) : Prop := ∃ E, IsEnumerator d E

theorem isEnumerator_iff {d : Nat → Term} (hd : ∀ n, (d n).Closed) (E : Term) :
    IsEnumerator d E ↔ E.Closed ∧ betaRange d = betaRange (fun k => E ⬝ c k) := by
  have eq (hc : E.Closed) := betaRange_eq_iff hd
    (e := fun k => E ⬝ c k) (fun k i => ⟨hc i, c_closed k i⟩)
  exact ⟨fun h => ⟨h.1, (eq h.1).mpr h.2⟩, fun h => ⟨h.1, (eq h.1).mp h.2⟩⟩

/-! ## Adequacy as a property of the set, not of the given order -/

/-- Def. 9(i–iii). Compare the generated set modulo β. `O` need not be `d 0` or normal;
`IsPredecessor` and `IsZeroTest` include closedness and impose no condition on `P O`. -/
def HasAdequateEnumeration (d : Nat → Term) : Prop :=
  ∃ O S Z P : Term, O.Closed ∧ S.Closed ∧ betaRange d = betaRange (iter S O) ∧
    IsPredecessor (iter S O) P ∧ IsZeroTest (iter S O) Z

theorem iter_closed {S O : Term} (hs : S.Closed) (ho : O.Closed) (n : Nat) :
    (iter S O n).Closed := by
  induction n with
  | zero => exact ho
  | succ _ ih => exact fun i => ⟨hs i, ih i⟩

/-- The other two clauses of Def. 9 force the iterates to be distinct modulo β. -/
theorem index_unique {e : Nat → Term} {P Z : Term} (hp : IsPredecessor e P)
    (hz : IsZeroTest e Z) {m n : Nat} (h : Conv (e m) (e n)) : m = n := by
  have ne (i) (eq : Conv (e 0) (e (i + 1))) :=
    not_conv_T_F (hz.2.1.symm.trans ((under Z eq).trans (hz.2.2 i)))
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => exact (ne n h).elim
  | succ m ih => cases n with
    | zero => exact (ne m h.symm).elim
    | succ n => exact congrArg Nat.succ (ih ((hp.2 m).symm.trans ((under P h).trans (hp.2 n))))

/-- Precisely a reordering of the *same* normal family into an adequate system in
Nour's sense. This also checks that asking for normal representatives adds no extra
condition on the witnesses of Def. 9 once the underlying family is normal. -/
theorem hasAdequateEnumeration_iff {d : Nat → Term} (hd : IsNormalFamily d) :
    HasAdequateEnumeration d ↔ ∃ p : Nat → Nat, Function.Bijective p ∧
      IsNumeralSystem (d ∘ p) ∧ IsAdequate (d ∘ p) := by
  constructor
  · rintro ⟨O, S, Z, P, ho, hs, eq, hp, hz⟩
    obtain ⟨into, onto⟩ := (betaRange_eq_iff hd.closed (iter_closed hs ho)).mp eq
    obtain ⟨p, out⟩ := Classical.skolem.mp into
    have inj : Function.Injective p := by
      intro m n h
      exact index_unique hp hz ((out m).trans (((hd.conv_iff _ _).mpr h).trans (out n).symm))
    have surj : Function.Surjective p := by
      intro n
      obtain ⟨k, hk⟩ := onto n
      exact ⟨k, (hd.conv_iff _ _).mp ((out k).symm.trans hk)⟩
    refine ⟨p, ⟨inj, surj⟩, ⟨fun n => hd.normal _, fun n => hd.closed _, hd.distinct.comp inj,
      ⟨S, hs, fun n => (under S (out n).symm).trans (out (n + 1))⟩,
      ⟨Z, hz.1, (under Z (out 0).symm).trans hz.2.1, fun n =>
        (under Z (out (n + 1)).symm).trans (hz.2.2 n)⟩⟩,
      P, hp.1, fun n => (under P (out (n + 1)).symm).trans ((hp.2 n).trans (out n))⟩
  · rintro ⟨p, bij, sys, P, hp⟩
    obtain ⟨S, hs⟩ := sys.successor
    obtain ⟨Z, hz⟩ := sys.zeroTest
    obtain ⟨cs, cp, cz, it, pred, zero, pos⟩ :=
      (fullAdequacy_iff_iter (sys.closed 0) S P Z).mp ⟨hs, hp, hz⟩
    refine ⟨_, S, Z, P, sys.closed 0, cs, ?_, ⟨cp, pred⟩, cz, zero, pos⟩
    apply (betaRange_eq_iff hd.closed (iter_closed cs (sys.closed 0))).mpr
    refine ⟨fun k => ⟨p k, it k⟩, fun n => ?_⟩
    obtain ⟨k, rfl⟩ := bij.2 n
    exact ⟨k, it k⟩

/-- A Def. 9 system already supplies the enumerator `λn.n S O` of Lemma 11. -/
theorem HasAdequateEnumeration.lambdaEnumerable {d : Nat → Term} (hd : IsNormalFamily d)
    (h : HasAdequateEnumeration d) : LambdaEnumerable d := by
  obtain ⟨O, S, _, _, ho, hs, eq, _⟩ := h
  obtain ⟨into, onto⟩ := (betaRange_eq_iff hd.closed (iter_closed hs ho)).mp eq
  let E := lam (var 0 ⬝ S ⬝ O)
  have run (k) : Conv (E ⬝ c k) (iter S O k) := by
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, hs.subst, ho.subst]
    exact c_iter k S O
  refine ⟨E, fun i => ⟨⟨Nat.zero_ne_add_one i, hs _⟩, ho _⟩, fun k => ?_, fun n => ?_⟩
  · obtain ⟨n, hn⟩ := into k
    exact ⟨n, (run k).trans hn⟩
  · obtain ⟨k, hk⟩ := onto n
    exact ⟨k, (run k).trans hk⟩

/-! ## Sanity checks -/

/-- Nour's Church family is both separable and λ-enumerable in the paper's convention. -/
theorem church_separable : Separable church :=
  ⟨flipArgs, flipArgs_closed, id, fun _ _ e => e, flip_church⟩

theorem church_enumerable : LambdaEnumerable church :=
  ⟨flipArgs, flipArgs_closed, fun k => ⟨k, flip_c k⟩, fun n => ⟨n, flip_c n⟩⟩

/-- Returning a numeral on every input does not suffice for Def. 6. -/
theorem not_constant_separator {d : Nat → Term} (hd : IsNormalFamily d) (k : Nat) :
    ¬ IsSeparator d (lam (c k)) := by
  intro h
  have out (n) : Conv (lam (c k) ⬝ d n) (c k) := by
    simpa only [inst, (c_closed k).subst] using (Beta.root (c k) (d n)).conv
  have reflect := ((isSeparator_iff hd _).mp h).2.2
  have e := (reflect _ _ ⟨hd.closed 0, 0, .refl _⟩ ⟨hd.closed 1, 1, .refl _⟩).mp
    ((out 0).trans (out 1).symm)
  exact Nat.zero_ne_one ((hd.conv_iff 0 1).mp e)

/-- All outputs lie in the family, but omitting even one class violates Lemma 11. -/
theorem not_enumerator_of_missed {d : Nat → Term} (hd : IsNormalFamily d) {E : Term}
    (h : ∀ k, Conv (E ⬝ c k) (d (k + 1))) : ¬ IsEnumerator d E := by
  intro e
  obtain ⟨k, hk⟩ := e.2.2 0
  exact Nat.succ_ne_zero k ((hd.conv_iff _ _).mp ((h k).symm.trans hk))

/-- Def. 9 holds for the Church family. The predecessor (cf. Lemma 5) runs a delayed
iteration: after `n+1` steps the continuation receives the numeral for `n`. -/
theorem church_adequate : HasAdequateEnumeration church := by
  apply (hasAdequateEnumeration_iff church_normalFamily).mpr
  refine ⟨id, Function.bijective_id, church_numeralSystem, ?_⟩
  let I := lam (var 0)
  let z := lam (church 0)
  let s := lam (lam (var 0 ⬝ (var 1 ⬝ churchSucc)))
  have cz : z.Closed := fun i => church_closed 0 (i + 1)
  have cs : s.Closed := by simp [s, Closed, Fresh, churchSucc]
  have step (a b : Term) : Conv (s ⬝ a ⬝ b) (b ⬝ (a ⬝ churchSucc)) := by
    apply Conv.trans (Beta.appL b (.root _ _)).conv
    simp only [inst, subst, up, single, church_successor.1.subst]
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, church_successor.1.subst, subst_rename]
    rw [subst_id]
    exact Conv.refl _
  have count (n) : Conv (iter s z n ⬝ churchSucc) (church n) := by
    induction n with
    | zero => exact (Beta.root _ _).conv
    | succ n ih => exact (step _ _).trans ((under churchSucc ih).trans (church_successor.2 n))
  refine ⟨lam (var 0 ⬝ z ⬝ s ⬝ I), fun i => ⟨⟨⟨Nat.zero_ne_add_one i, cz _⟩, cs _⟩,
    Nat.zero_ne_add_one _⟩, fun n => ?_⟩
  change Conv (_ ⬝ church (n + 1)) (church n)
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, cs.subst, cz.subst]
  apply Conv.trans ((church_headRed (n + 1) z s).conv.map (· ⬝ I) (Beta.appL I))
  exact (step _ I).trans ((Beta.root (var 0) _).conv.trans (count n))

/-- Even allowing arbitrary reordering and non-normal iterates, a singleton β-class
cannot be an adequate numeral system. -/
theorem not_adequate_constant (t : Term) : ¬ HasAdequateEnumeration (fun _ => t) := by
  rintro ⟨O, S, _, _, ho, hs, eq, hp, hz⟩
  have same (n) : Conv (iter S O n) t := by
    have mem : betaRange (iter S O) (iter S O n) := ⟨iter_closed hs ho n, n, .refl _⟩
    rw [← eq] at mem
    exact mem.2.choose_spec
  exact Nat.zero_ne_one (index_unique hp hz ((same 0).trans (same 1).symm))

end StatmanBarendregt
