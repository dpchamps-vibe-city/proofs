import Support.StatmanBarendregt
import Mathlib.Tactic.DeriveCountable
import Mathlib.Logic.Equiv.Nat

-- Independent tests: no Submission import, counter or target theorem.
namespace AdequacyReview
open Tronci Tronci.Term StatmanBarendregt

private theorem erase {u : Term} (hu : u.Closed) (a : Term) : Conv (lam u ⬝ a) u := by
  simpa only [inst, hu.subst] using (Beta.root u a).conv

/-- Def. 9(i) cannot mean literal syntax equality with a β-saturated set:
there would be two different raw terms at the unique index for e₀. -/
theorem noLiteralRange {d e : Nat → Term} {P Z : Term}
    (hp : IsPredecessor e P) (hz : IsZeroTest e Z) :
    ¬ ∀ M, betaRange d M ↔ ∃ k, M = e k := by
  intro raw
  obtain ⟨ho, j, hj⟩ := (raw (e 0)).mpr ⟨0, rfl⟩
  have same (a : Term) (ha : a.Closed) : lam (e 0) ⬝ a = e 0 := by
    have h := erase ho a
    obtain ⟨k, hk⟩ := (raw (lam (e 0) ⬝ a)).mp ⟨fun i => ⟨ho (i + 1), ha i⟩, j, h.trans hj⟩
    rw [hk] at h
    exact hk.trans (congrArg e (index_unique hp hz h))
  have h := (same T (by simp [T, Closed, Fresh])).trans (same F (by simp [F, Closed, Fresh])).symm
  exact not_conv_T_F ((app.inj h).2 ▸ Conv.refl _)

/-- Changing an erased argument can take a closed term outside the set, despite conversion. -/
theorem closureBoundary {d : Nat → Term} (hd : IsNormalFamily d) (n : Nat) :
    betaRange d (lam (d n) ⬝ T) ∧ ¬ betaRange d (lam (d n) ⬝ var 0) ∧
    Conv (lam (d n) ⬝ T) (lam (d n) ⬝ var 0) := by
  have ht : T.Closed := by simp [T, Closed, Fresh]
  have h := erase (hd.closed n) T
  exact ⟨⟨fun i => ⟨hd.closed n (i + 1), ht i⟩, n, h⟩,
    fun hm => (hm.1 0).2 rfl, h.trans (erase (hd.closed n) (var 0)).symm⟩

/-- Def. 6 directly from the output equations. Use l = id for equation (1),
or the separator's own label for a reindexed presentation. Coverage alone
suffices; neither V nor e needs to be normal, closed or effectively given. -/
theorem defSix {V : Term → Prop} {e : Nat → Term} {D : Term} {l : Nat → Nat}
    (cover : ∀ M, V M → ∃ i, Conv M (e i)) (closed : D.Closed)
    (inj : Function.Injective l) (out : ∀ i, Conv (D ⬝ e i) (c (l i))) :
    D.Closed ∧ (∀ M, V M → ∃ n, Conv (D ⬝ M) (c n)) ∧
    ∀ M N, V M → V N → (Conv (D ⬝ M) (D ⬝ N) ↔ Conv M N) := by
  have lift {u v} (h : Conv u v) := h.map (app D) (Beta.appR D)
  refine ⟨closed, ?_, ?_⟩
  · intro M hM
    obtain ⟨i, hi⟩ := cover M hM
    exact ⟨l i, (lift hi).trans (out i)⟩
  · intro M N hM hN
    obtain ⟨i, hi⟩ := cover M hM
    obtain ⟨j, hj⟩ := cover N hN
    refine ⟨fun eq => ?_, lift⟩
    have h := ((lift hi).trans (out i)).symm.trans (eq.trans ((lift hj).trans (out j)))
    have ij := inj ((c_conv_iff _ _).mp h)
    exact hi.trans (ij.symm ▸ hj.symm)

private theorem transport {d : Nat → Term} (heq : betaRange d = betaRange church) :
    HasAdequateEnumeration d := by
  obtain ⟨O, S, Z, P, ho, hs, h, hp, hz⟩ := church_adequate
  exact ⟨O, S, Z, P, ho, hs, heq.trans h, hp, hz⟩

theorem reindexed {p : Nat → Nat} (hp : Function.Bijective p) :
    IsNormalFamily (church ∘ p) ∧ HasAdequateEnumeration (church ∘ p) ∧
    IsSeparator (church ∘ p) flipArgs := by
  have hd : IsNormalFamily (church ∘ p) :=
    ⟨fun n => church_normal (p n), fun n => church_closed (p n), church_injective.comp hp.1⟩
  refine ⟨hd, transport ?_, flipArgs_closed, p, hp.1, fun n => flip_church (p n)⟩
  apply (betaRange_eq_iff hd.closed church_closed).mpr
  refine ⟨?_, fun n => ⟨p n, .refl _⟩⟩
  intro k
  obtain ⟨n, rfl⟩ := hp.2 k
  exact ⟨n, .refl _⟩

deriving instance Countable for Tronci.Term

/-- Even allowing open programs, no reader of the given indices need exist.
In block i, move church (2i) to position 2i+1 exactly if program i sends it to c (2i). -/
theorem noForcedIndex : ∃ d : Nat → Term,
    IsNormalFamily d ∧ HasAdequateEnumeration d ∧ IsSeparator d flipArgs ∧
    ∀ D : Term, ¬ ∀ n, Conv (D ⬝ d n) (c n) := by
  classical
  let : Nonempty Term := ⟨T⟩
  obtain ⟨program, all⟩ := exists_surjective_nat Term
  let v := Equiv.boolProdNatEquivNat
  let hit (i : Nat) := Conv (program i ⬝ church (v (false, i))) (c (v (false, i)))
  let swap (b : Bool × Nat) := (if hit b.2 then !b.1 else b.1, b.2)
  have inv : Function.Involutive swap := by
    rintro ⟨b, i⟩
    by_cases h : hit i <;> simp [swap, h]
  let p := fun n => v (swap (v.symm n))
  have pinv : Function.Involutive p := by
    intro n
    simp only [p, Equiv.symm_apply_apply, inv _, Equiv.apply_symm_apply]
  obtain ⟨hd, ha, sep⟩ := reindexed pinv.bijective
  refine ⟨church ∘ p, hd, ha, sep, ?_⟩
  intro D returns
  obtain ⟨i, rfl⟩ := all D
  by_cases h : hit i
  · have move : p (v (true, i)) = v (false, i) := by simp [p, swap, h]
    have bad := returns (v (true, i))
    rw [Function.comp_apply, move] at bad
    have clash := (c_conv_iff _ _).mp (Conv.trans (Conv.symm h) bad)
    cases v.injective clash
  · have stay : p (v (false, i)) = v (false, i) := by simp [p, swap, h]
    apply h
    simpa only [Function.comp_apply, stay] using returns (v (false, i))

/-- Drop *only* normality. A new, syntactically distinct representative of the
zero class breaks the indexed conclusion but leaves Def. 6 on V unaffected. -/
theorem duplicateClass : ∃ d : Nat → Term, (∀ n, (d n).Closed) ∧ Function.Injective d ∧
    betaRange d = betaRange church ∧ HasAdequateEnumeration d ∧ ¬ Separable d := by
  let d : Nat → Term := fun n => Nat.casesOn n (lam (church 0) ⬝ T) church
  have hc : ∀ n, (d n).Closed := by
    rintro (_ | n)
    · have ht : T.Closed := by simp [T, Closed, Fresh]
      exact fun i => ⟨church_closed 0 (i + 1), ht i⟩
    · exact church_closed n
  have inj : Function.Injective d := by
    rintro (_ | m) (_ | n) h
    · rfl
    · cases h
    · cases h
    · exact congrArg Nat.succ (church_injective h)
  have h01 : Conv (d 0) (d 1) := erase (church_closed 0) T
  have eq : betaRange d = betaRange church := by
    apply (betaRange_eq_iff hc church_closed).mpr
    refine ⟨fun k => ⟨k + 1, .refl _⟩, ?_⟩
    rintro (_ | n)
    · exact ⟨0, h01.symm⟩
    · exact ⟨n, .refl _⟩
  refine ⟨d, hc, inj, eq, transport eq, ?_⟩
  rintro ⟨D, _, label, hi, out⟩
  have clash := (out 0).symm.trans ((h01.map (app D) (Beta.appR D)).trans (out 1))
  exact Nat.zero_ne_one (hi ((c_conv_iff _ _).mp clash))

/- Test the missing equation at zero and the project's restriction to normal families. -/
private def delta := lam (var 0 ⬝ var 0)
private def loop := delta ⬝ delta
private theorem loopClosed : loop.Closed := by simp [loop, delta, Closed, Fresh]

private theorem loopStep {u : Term} (h : Beta loop u) : u = loop := by
  have hn : delta.Normal := by
    intro _ e
    cases e with | lam e => cases e with
      | appL _ s | appR _ s => cases s
  cases h with
  | root => rfl
  | appL _ s | appR _ s => exact (hn _ s).elim

private theorem noNormal {P : Term → Prop} {u : Term} (start : P u)
    (step : ∀ {a b}, P a → Beta a b → P b) (red : ∀ a, P a → Beta a a) :
    ∀ t, Conv u t → ¬ t.Normal := by
  intro t e ht
  obtain ⟨v, a, b⟩ := e.join
  have h : P v := by
    clear b
    induction a with
    | refl => exact start
    | tail _ s ih => exact step ih s
  rw [(Relation.reflTransGen_iff_eq ht).mp b] at h
  exact ht t (red t h)

private theorem under (f : Term) {u v : Term} (h : Conv u v) : Conv (f ⬝ u) (f ⬝ v) :=
  h.map (app f) (Beta.appR f)

private theorem second (a b : Term) : Conv (F ⬝ a ⬝ b) b :=
  (Beta.appL b (.root (lam (var 0)) a)).conv.trans (Beta.root (var 0) b).conv

/-- There are actual Def. 9 witnesses on the normal Church family with P O =β Ω.
The discarded call at zero cannot be justified by normalization of its argument. -/
theorem poisonZero : ∃ O S Z P : Term, O.Closed ∧ S.Closed ∧
    betaRange church = betaRange (iter S O) ∧ IsPredecessor (iter S O) P ∧
    IsZeroTest (iter S O) Z ∧ Conv (P ⬝ O) loop ∧ ∀ t, Conv (P ⬝ O) t → ¬ t.Normal := by
  obtain ⟨O, S, Z, P, ho, hs, eq, hp, hz⟩ := church_adequate
  let R := lam (Z ⬝ var 0 ⬝ loop ⬝ (P ⬝ var 0))
  have run (x b : Term) (e : Conv (Z ⬝ x) b) : Conv (R ⬝ x) (b ⬝ loop ⬝ (P ⬝ x)) := by
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, Term.subst, single, hz.1.subst, hp.1.subst, loopClosed.subst]
    exact e.map (fun y => y ⬝ loop ⬝ (P ⬝ x)) (fun s => .appL _ (.appL _ s))
  have zero : Conv (R ⬝ O) loop := by
    apply (run O T hz.2.1).trans
    apply Conv.trans (Beta.appL _ (.root (lam (var 1)) loop)).conv
    change Conv (lam (loop.rename Nat.succ) ⬝ (P ⬝ O)) loop
    simpa only [inst_shift] using (Beta.root (loop.rename Nat.succ) (P ⬝ O)).conv
  refine ⟨O, S, Z, R, ho, hs, eq, ⟨?_, ?_⟩, hz, zero, ?_⟩
  · exact fun i => ⟨⟨⟨hz.1 _, Nat.zero_ne_add_one i⟩, loopClosed _⟩, hp.1 _, Nat.zero_ne_add_one i⟩
  · intro n
    exact (run _ _ (hz.2.2 n)).trans ((second _ _).trans (hp.2 n))
  · have bad := noNormal (P := fun t => t = loop) (u := loop) rfl
      (by rintro _ _ rfl h; exact loopStep h) (by rintro _ rfl; exact .root _ _)
    exact fun t h => bad t (zero.symm.trans h)

-- The second projection recovers u, but no reduction can discard Ω inside tag u.
private def tag (u : Term) := lam (var 0 ⬝ loop ⬝ u)
private theorem tagClosed {u} (h : Closed u) : (tag u).Closed :=
  fun i => ⟨⟨Nat.zero_ne_add_one i, loopClosed _⟩, h _⟩
private theorem tagMap {u v} (h : Conv u v) : Conv (tag u) (tag v) :=
  h.map tag (fun s => .lam (.appR _ s))
private theorem project {u} (h : Closed u) : Conv (tag u ⬝ F) u := by
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, Term.subst, single, loopClosed.subst, h.subst]
  exact second _ _

private theorem stuck (u : Term) : ∀ t, Conv (tag u) t → ¬ t.Normal := by
  apply noNormal (P := fun t => ∃ a, t = tag a) ⟨u, rfl⟩
  · rintro _ _ ⟨a, rfl⟩ s
    cases s with | lam s => cases s with
      | appR _ _ => exact ⟨_, rfl⟩
      | appL _ s => cases s with
        | appL _ s => cases s
        | appR _ s => rw [loopStep s]; exact ⟨_, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact .lam (.appL _ (.appR _ (.root _ _)))

private def act (A : Term) := lam (tag (A ⬝ (var 1 ⬝ F)))
private theorem fc : F.Closed := by simp [F, Closed, Fresh]
private theorem actClosed {A} (ha : Closed A) : (act A).Closed :=
  fun i => ⟨⟨Nat.zero_ne_add_one _, loopClosed _⟩, ha _, by simp [Fresh], fc _⟩
private theorem actOn {A u} (ha : Closed A) (hu : Closed u) :
    Conv (act A ⬝ tag u) (tag (A ⬝ u)) := by
  apply Conv.trans (Beta.root _ _).conv
  simp only [tag, inst, Term.subst, up, single, ha.subst, fc.subst, loopClosed.subst]
  change Conv (tag (A ⬝ ((tag u).rename Nat.succ ⬝ F))) (tag (A ⬝ u))
  rw [(tagClosed hu).rename]
  exact tagMap (under _ (project hu))

/-- The restriction really does narrow the *domain*. Tag every Church iterate
with Ω and lift its operations through the second projection. -/
theorem outsideNormalScope : ∃ O S Z P : Term, O.Closed ∧ S.Closed ∧
    IsPredecessor (iter S O) P ∧ IsZeroTest (iter S O) Z ∧
    ∀ d, IsNormalFamily d → betaRange d ≠ betaRange (iter S O) := by
  obtain ⟨O, S, Z, P, ho, hs, _, hp, hz⟩ := church_adequate
  let e := iter S O
  let f := iter (act S) (tag O)
  let test := lam (Z ⬝ (var 0 ⬝ F))
  have closed (n) : (e n).Closed := iter_closed hs ho n
  have it (n) : Conv (f n) (tag (e n)) := by
    induction n with
    | zero => exact .refl _
    | succ n ih => exact (under (act S) ih).trans (actOn hs (closed n))
  have check (n) : Conv (test ⬝ f n) (Z ⬝ e n) := by
    apply (under test (it n)).trans
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, Term.subst, single, hz.1.subst, fc.subst]
    exact under Z (project (closed n))
  refine ⟨tag O, act S, test, act P, tagClosed ho, actClosed hs, ⟨actClosed hp.1, ?_⟩,
    ⟨fun i => ⟨hz.1 _, Nat.zero_ne_add_one i, fc _⟩, (check 0).trans hz.2.1,
      fun n => (check (n+1)).trans (hz.2.2 n)⟩, ?_⟩
  · intro n
    exact (under (act P) (it (n+1))).trans ((actOn hp.1 (closed (n+1))).trans
      ((tagMap (hp.2 n)).trans (it n).symm))
  · intro d hd eq
    have mem : betaRange f (tag O) := ⟨tagClosed ho, 0, .refl _⟩
    obtain ⟨_, n, h⟩ := (show betaRange d (tag O) by rw [eq]; exact mem)
    exact stuck O _ h (hd.normal n)

#print axioms church_adequate
#print axioms flip_church
#print axioms noLiteralRange
#print axioms closureBoundary
#print axioms defSix
#print axioms transport
#print axioms reindexed
#print axioms noForcedIndex
#print axioms duplicateClass
#print axioms poisonZero
#print axioms outsideNormalScope
end AdequacyReview
