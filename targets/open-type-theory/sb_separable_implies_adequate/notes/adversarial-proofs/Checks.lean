import Support.StatmanBarendregt
import Mathlib.Tactic.DeriveCountable

/-! Independent checks: no Submission imports. `church` is base-first; `c` is
Statman–Barendregt's step-first code. `flipArgs` exchanges the two conventions. -/
namespace Review
open Tronci Tronci.Term StatmanBarendregt

private theorem under (f : Term) {u v : Term} (h : Conv u v) : Conv (f ⬝ u) (f ⬝ v) :=
  h.map (app f) (Beta.appR f)

/-! Try to get a spurious hit with an arbitrary presentation of a counter.
No first-occurrence, monotonicity or normality assumption here. -/
theorem roundTrip {d : Nat → Term} {g : Nat → Nat} {E D : Term}
    (into : ∀ k, ∃ i, Conv (E ⬝ c k) (d i))
    (enc : ∀ i, Conv (D ⬝ d i) (c (g i))) (dec : ∀ i, Conv (E ⬝ c (g i)) (d i))
    {k : Nat} {y : Term} (hy : Conv y (c k)) :
    Conv (D ⬝ (E ⬝ y)) y ↔ ∃ i, g i = k := by
  constructor
  · intro hit
    obtain ⟨i, hi⟩ := into k
    have code := (under D ((under E hy).trans hi)).trans (enc i)
    exact ⟨i, (c_conv_iff _ _).mp (code.symm.trans (hit.trans hy))⟩
  · rintro ⟨i, rfl⟩
    exact (under D ((under E hy).trans (dec i))).trans ((enc i).trans hy.symm)

/-! A concrete stream 0,0,1,0,2,0,3,0,... . After every positive class the
next *different* class is old. The odd branch discards a self-reproducing redex. -/
private def loop : Term := lam (var 0 ⬝ var 0) ⬝ lam (var 0 ⬝ var 0)
private def seed : Term := lam (lam (var 1 ⬝ church 0))
private def bump (x : Term) : Term := lam (x ⬝ (churchSucc ⬝ var 0))
-- λp x y. p y (λk. x (succ k))
private def tick : Term := lam (lam (lam (var 2 ⬝ var 0 ⬝ bump (var 2))))
private def oddCase : Term := lam (lam (church 0) ⬝ loop)
def stream : Term := lam (var 0 ⬝ tick ⬝ seed ⬝ lam (var 0) ⬝ oddCase)

private theorem tickClosed : tick.Closed := by simp [tick, bump, churchSucc, Closed, Fresh]
private theorem seedClosed : seed.Closed := by simp [seed, church, iter, Closed, Fresh]
private theorem oddClosed : oddCase.Closed := by simp [oddCase, church, iter, loop, Closed, Fresh]
private theorem bumpClosed {x : Term} (hx : x.Closed) : (bump x).Closed := by
  intro i; exact ⟨hx _, church_successor.1 _, Nat.zero_ne_add_one _⟩

private theorem tickStep (n : Nat) {x y : Term} (hx : x.Closed) :
    Conv (iter tick seed (n+1) ⬝ x ⬝ y) (iter tick seed n ⬝ y ⬝ bump x) := by
  have h := iter_closed tickClosed seedClosed n
  rw [iter]
  apply Conv.trans (Beta.appL _ (.appL _ (.root _ _))).conv
  simp only [bump, inst, subst, up, single, rename, h.rename, church_successor.1.subst]
  apply Conv.trans (Beta.appL _ (.root _ _)).conv
  simp only [inst, subst, up, single, h.subst, hx.rename, church_successor.1.subst]
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, up, single, h.subst, hx.subst, church_successor.1.subst]
  exact .refl _

private theorem evenRun (n : Nat) {x y : Term} (hx : x.Closed) (hy : y.Closed) :
    Conv (iter tick seed (2*n) ⬝ x ⬝ y) (x ⬝ church n) := by
  induction n generalizing x y with
  | zero =>
    apply Conv.trans (Beta.appL _ (.root _ _)).conv
    simp only [inst, subst, up, single, hx.rename, (church_closed 0).subst]
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, hx.subst, (church_closed 0).subst]
    exact .refl _
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    apply (tickStep _ hx).trans
    apply (tickStep _ hy).trans
    apply (ih (bumpClosed hx) (bumpClosed hy)).trans
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, hx.subst, church_successor.1.subst]
    exact under x (church_successor.2 n)

private theorem run (k : Nat) : Conv (stream ⬝ c k)
    (iter tick seed k ⬝ lam (var 0) ⬝ oddCase) := by
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, tickClosed.subst, seedClosed.subst, oddClosed.subst]
  exact (c_iter k tick seed).map (· ⬝ lam (var 0) ⬝ oddCase) (fun h => .appL _ (.appL _ h))

theorem streamValues (n : Nat) : Conv (stream ⬝ c (2*n)) (church n) ∧
    Conv (stream ⬝ c (2*n+1)) (church 0) := by
  have hi : (lam (var 0)).Closed := fun i => Nat.zero_ne_add_one i
  constructor
  · exact (run _).trans ((evenRun n hi oddClosed).trans (Beta.root (var 0) _).conv)
  · apply (run _).trans
    apply (tickStep _ hi).trans
    apply (evenRun n oddClosed (bumpClosed hi)).trans
    exact (Beta.root _ _).conv.trans (Beta.root _ _).conv

theorem streamEnum : IsEnumerator church stream := by
  refine ⟨fun i => ⟨⟨⟨⟨Nat.zero_ne_add_one i, tickClosed _⟩, seedClosed _⟩,
    Nat.zero_ne_add_one _⟩, oddClosed _⟩, ?_, fun n => ⟨_, (streamValues n).1⟩⟩
  intro k
  obtain ⟨n, hn⟩ : ∃ n, k = 2*n ∨ k = 2*n+1 := ⟨k/2, by omega⟩
  rcases hn with rfl | rfl
  · exact ⟨n, (streamValues n).1⟩
  · exact ⟨0, (streamValues n).2⟩

-- A valid separator is not automatically a right inverse of the enumerator.
theorem badLabels : IsSeparator church flipArgs ∧
    ¬ Conv (stream ⬝ (flipArgs ⬝ church 1)) (church 1) := by
  refine ⟨⟨flipArgs_closed, id, fun _ _ h => h, flip_church⟩, fun h => ?_⟩
  have z := (under stream (flip_church 1)).trans (streamValues 0).2
  exact Nat.zero_ne_one ((church_normalFamily.conv_iff _ _).mp (z.symm.trans h))

-- The even labels do decode. Derive their program directly by doubling each step.
private def twiceStep : Term := lam (var 2 ⬝ (var 2 ⬝ var 0))
def twice : Term := lam (lam (lam (var 2 ⬝ var 0 ⬝ twiceStep)))

theorem twiceCode (n : Nat) : Conv (twice ⬝ church n) (c (2*n)) := by
  have count : Conv (iter twiceStep (var 0) n) (iter (var 1) (var 0) (2*n)) := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega]
      exact (Beta.root _ _).conv.trans (under (var 1) (under (var 1) ih))
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, up, single, (church_closed n).rename]
  exact ((church_headRed n (var 0) twiceStep).conv.trans count).map
    (fun t => lam (lam t)) (fun h => .lam (.lam h))

theorem exactHits {k : Nat} {y : Term} (hy : Conv y (c k)) :
    Conv (twice ⬝ (stream ⬝ y)) y ↔ ∃ n, 2*n = k :=
  roundTrip (g := fun n => 2*n) streamEnum.2.1 twiceCode (fun n => (streamValues n).1) hy

theorem twiceClosed : twice.Closed := by simp [twice, twiceStep, Closed, Fresh]

/-! Force a non-first selection. Delay the class 0 to any chosen odd position;
then even position 0 is no longer a hit. The least hit can itself be positive. -/
def late (r : Nat) : Term :=
  lam (churchZeroTest ⬝ var 0 ⬝ c (2*r+1) ⬝ (twice ⬝ var 0))

private def pos (r n : Nat) := if n = 0 then 2*r+1 else 2*n

private theorem lateCodes (r n : Nat) : Conv (late r ⬝ church n) (c (pos r n)) ∧
    Conv (stream ⬝ c (pos r n)) (church n) := by
  have runLate : Conv (late r ⬝ church n)
      (churchZeroTest ⬝ church n ⬝ c (2*r+1) ⬝ (twice ⬝ church n)) := by
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, church_zeroTest.1.subst, (c_closed _).subst, twiceClosed.subst]
    exact .refl _
  have lift {b : Term} (h : Conv (churchZeroTest ⬝ church n) b) := runLate.trans
    (h.map (· ⬝ c (2*r+1) ⬝ (twice ⬝ church n)) (fun a => .appL _ (.appL _ a)))
  cases n with
  | zero =>
    refine ⟨(lift church_zeroTest.2.1).trans ?_, (streamValues r).2⟩
    apply Conv.trans (Beta.appL _ (.root _ _)).conv
    simp only [inst, subst, up, single, (c_closed _).rename]
    apply Conv.trans (Beta.root _ _).conv
    rw [inst, (c_closed _).subst]
    exact .refl _
  | succ n =>
    refine ⟨(lift (church_zeroTest.2.2 n)).trans ?_, (streamValues (n+1)).1⟩
    apply Conv.trans (Beta.appL _ (.root _ _)).conv
    exact (Beta.root (var 0) _).conv.trans (twiceCode _)

theorem lateHits (r : Nat) : (late r).Closed ∧ ∀ k y, Conv y (c k) →
    (Conv (late r ⬝ (stream ⬝ y)) y ↔ k = 2*r+1 ∨ ∃ n, k = 2*(n+1)) := by
  refine ⟨fun i => ⟨⟨⟨church_zeroTest.1 _, Nat.zero_ne_add_one i⟩, c_closed _ _⟩,
    twiceClosed _, Nat.zero_ne_add_one i⟩, fun k y hy => ?_⟩
  rw [roundTrip (g := pos r) streamEnum.2.1 (fun n => (lateCodes r n).1)
    (fun n => (lateCodes r n).2) hy]
  constructor
  · rintro ⟨(_ | n), h⟩
    · exact .inl h.symm
    · exact .inr ⟨n, h.symm⟩
  · rintro (h | ⟨n, h⟩)
    · exact ⟨0, h.symm⟩
    · exact ⟨n+1, h.symm⟩

/-! Count syntax, not β-classes. The choices below are mathematical, not programs. -/
deriving instance Countable for Tronci.Term

private theorem listTerms : ∃ t : Nat → Term, Function.Surjective t := by
  let : Nonempty Term := ⟨T⟩
  exact exists_surjective_nat _

private theorem subfamily {p : Nat → Nat} (hp : Function.Injective p) :
    IsNormalFamily (church ∘ p) ∧ Separable (church ∘ p) :=
  ⟨⟨fun _ => church_normal _, fun _ => church_closed _, church_injective.comp hp⟩,
    flipArgs, flipArgs_closed, p, hp, fun _ => flip_church _⟩

/-- All premises hold, even with the repetitive stream above. But *no* term
implements successor in this order. The conclusion holds by the Church example. -/
theorem hostileOrder : ∃ d, IsNormalFamily d ∧ IsEnumerator d stream ∧ Separable d ∧
    HasAdequateEnumeration d ∧ ¬ ∃ S, IsSuccessor d S := by
  classical
  obtain ⟨t, cover⟩ := listTerms
  let hit (i : Nat) := Conv (t i ⬝ church (3*i)) (church (3*i+1))
  -- Each block starts at 3i. Swap the other two positions iff tᵢ predicts 3i+1.
  let p (k : Nat) := if hit (k/3) then
    (if k%3 = 1 then k+1 else if k%3 = 2 then k-1 else k) else k
  have block (k) : p k / 3 = k / 3 := by unfold p; split_ifs <;> omega
  have inv (k) : p (p k) = k := by
    change (if hit (p k/3) then (if p k%3 = 1 then p k+1 else if p k%3 = 2 then p k-1 else p k)
      else p k) = k
    rw [block]
    unfold p
    split_ifs <;> omega
  have inj : Function.Injective p := fun i j h => (inv i).symm.trans ((congrArg p h).trans (inv j))
  obtain ⟨hn, hs⟩ := subfamily inj
  have same : betaRange (church ∘ p) = betaRange church := by
    apply (betaRange_eq_iff hn.closed church_closed).mpr
    refine ⟨fun k => ⟨p k, ?_⟩, fun n => ⟨p n, .refl _⟩⟩
    rw [Function.comp_apply, inv]; exact .refl _
  have enum := (isEnumerator_iff church_closed stream).mp streamEnum
  refine ⟨church ∘ p, hn, (isEnumerator_iff hn.closed stream).mpr ⟨enum.1, same.trans enum.2⟩,
    hs, ?_, ?_⟩
  · unfold HasAdequateEnumeration
    rw [same]
    exact church_adequate
  · rintro ⟨S, hS⟩
    obtain ⟨i, rfl⟩ := cover S
    have start : p (3*i) = 3*i := by unfold p; split_ifs <;> omega
    have next : p (3*i+1) = if hit i then 3*i+2 else 3*i+1 := by
      unfold p
      rw [show (3*i+1)/3 = i by omega]
      split_ifs <;> omega
    have h := hS.2 (3*i)
    rw [Function.comp_apply, Function.comp_apply, start, next] at h
    split at h
    · rename_i yes
      have eq := (church_normalFamily.conv_iff _ _).mp (Conv.trans (Conv.symm yes) h)
      omega
    · rename_i no
      exact no h

/-- Each half of enumerability is possible separately. Requiring just one
of them (or allowing different witnesses) makes the implication false. -/
theorem splitWitnesses : ∃ d, IsNormalFamily d ∧ Separable d ∧
    (∃ E : Term, E.Closed ∧ ∀ i, ∃ k, Conv (E ⬝ c k) (d i)) ∧
    (∃ E : Term, E.Closed ∧ ∀ k, ∃ i, Conv (E ⬝ c k) (d i)) ∧
    ¬ LambdaEnumerable d ∧ ¬ HasAdequateEnumeration d := by
  classical
  obtain ⟨t, cover⟩ := listTerms
  let emits (i : Nat) := ∃ k, Conv (t i ⬝ c k) (church (2*i))
  let p (i : Nat) := if emits i then 2*i+1 else 2*i
  have inj : Function.Injective p := by
    intro i j h
    unfold p at h
    split_ifs at h <;> omega
  obtain ⟨hn, hs⟩ := subfamily inj
  have absent : ¬ LambdaEnumerable (church ∘ p) := by
    rintro ⟨E, _, into, onto⟩
    obtain ⟨i, rfl⟩ := cover E
    by_cases h : emits i
    · obtain ⟨k, hk⟩ := h
      obtain ⟨j, hj⟩ := into k
      have eq : 2*i = p j := (church_normalFamily.conv_iff _ _).mp (hk.symm.trans hj)
      have ij : i = j := by unfold p at eq; split_ifs at eq <;> omega
      subst j
      have he : emits i := ⟨k, hk⟩
      simp [p, he] at eq
    · obtain ⟨k, hk⟩ := onto i
      exact h ⟨k, by simpa [p, h] using hk⟩
  refine ⟨church ∘ p, hn, hs, ⟨flipArgs, flipArgs_closed, fun i => ⟨p i, flip_c _⟩⟩,
    ⟨lam (church (p 0)), fun _ => church_closed _ _, fun k => ⟨0, ?_⟩⟩,
    absent, fun ha => absent (ha.lambdaEnumerable hn)⟩
  simpa only [inst, (church_closed (p 0)).subst, Function.comp_apply] using
    (Beta.root (church (p 0)) (c k)).conv

/-! Three scope checks for the source's conventions. -/

/-- Reading Def. 9(i) as literal syntax coverage fails even for the Church set. -/
theorem rawImpossible (O S : Term) :
    ¬ ∀ M, betaRange church M → ∃ n, iter S O n = M := by
  intro covers
  have only (i : Nat) : O = church i := by
    obtain ⟨k, hk⟩ := covers _ ⟨church_closed i, i, .refl _⟩
    cases k with
    | zero => exact hk
    | succ => contradiction
  exact Nat.zero_ne_one (church_injective ((only 0).symm.trans (only 1)))

-- Def. 6 on a set, not the indexed predicate (which excludes repeated classes).
def setSep (V : Term → Prop) : Prop := ∃ D : Term, D.Closed ∧
  (∀ M, V M → ∃ k, Conv (D ⬝ M) (c k)) ∧
  ∀ M N, V M → V N → (Conv (D ⬝ M) (D ⬝ N) ↔ Conv M N)

/-- Infinitely many syntactic members of a saturated set need not be enough. -/
theorem oneClass : ∃ d, (∃ u : Nat → Term, Function.Injective u ∧ ∀ n, betaRange d (u n)) ∧
    LambdaEnumerable d ∧ setSep (betaRange d) ∧ ¬ HasAdequateEnumeration d := by
  let d := fun _ : Nat => c 0
  have out (t : Term) : Conv (lam (c 0) ⬝ t) (c 0) := (Beta.root _ _).conv
  have hc : (lam (c 0)).Closed := fun _ => c_closed _ _
  refine ⟨d, ⟨fun n => lam (c 0) ⬝ church n, fun _ _ h => church_injective (app.inj h).2,
    fun n => ⟨fun i => ⟨hc i, church_closed n i⟩, 0, out _⟩⟩,
    ⟨_, hc, fun _ => ⟨0, out _⟩, fun _ => ⟨0, out _⟩⟩,
    ⟨_, hc, fun M _ => ⟨0, out M⟩, ?_⟩, not_adequate_constant _⟩
  rintro M N ⟨_, _, hm⟩ ⟨_, _, hn⟩
  exact ⟨fun _ => hm.trans hn.symm, under _⟩

/-- Projecting the first component separates pairs ⟨cₙ,Ω⟩, but Ω survives in
any reduct. No normal family presents this β-saturated set. -/
def tag (n : Nat) : Term := lam (var 0 ⬝ c n ⬝ loop)

private theorem noNormalTag (u : Term) (hu : u.Normal) : ¬ Conv (tag 0) u := by
  have rigid : ∀ {v}, Beta (tag 0) v → v = tag 0 := by
    have norm : (lam (var 0 ⬝ var 0)).Normal := by
      intro _ h
      cases h with | lam h => cases h with
        | appL _ e => cases e
        | appR _ e => cases e
    intro v h
    cases h with | lam h =>
      cases h with
      | appL _ b =>
        cases b with
        | appL _ a => cases a
        | appR _ a => cases a with | lam a => cases a with | lam a => cases a
      | appR _ b =>
        cases b with
        | root => rfl
        | appL _ a => exact (norm _ a).elim
        | appR _ a => exact (norm _ a).elim
  intro h
  obtain ⟨v, e, f⟩ := h.join
  have same : v = tag 0 := by
    clear f
    induction e with
    | refl => rfl
    | tail _ a ih => exact rigid (ih ▸ a)
  have eq : u = tag 0 := ((Relation.reflTransGen_iff_eq hu).mp f).symm.trans same
  rw [eq] at hu
  exact hu _ (.lam (.appR _ (.root _ _)))

theorem outsideNormalScope : (∀ n, (tag n).Closed) ∧ LambdaEnumerable tag ∧
    (∀ i j, Conv (tag i) (tag j) → i = j) ∧ setSep (betaRange tag) ∧
    ¬ ∃ d, IsNormalFamily d ∧ betaRange d = betaRange tag := by
  let E := lam (lam (var 0 ⬝ var 1 ⬝ loop))
  let D := lam (var 0 ⬝ T)
  have closed (n : Nat) : (tag n).Closed := by
    intro i; simp [tag, loop, Fresh, c_closed n _]
  have produce (n : Nat) : Conv (E ⬝ c n) (tag n) := by
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, up, single, (c_closed n).rename]
    exact .refl _
  have project (n : Nat) : Conv (D ⬝ tag n) (c n) := by
    apply Conv.trans (Beta.root _ _).conv
    change Conv (tag n ⬝ T) _
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, (c_closed n).subst]
    apply Conv.trans (Beta.appL _ (.root _ _)).conv
    simp only [inst, subst, up, single, (c_closed n).rename]
    apply Conv.trans (Beta.root _ _).conv
    rw [inst, (c_closed n).subst]
    exact .refl _
  refine ⟨closed, ⟨E, by simp [E, loop, Closed, Fresh], fun k => ⟨k, produce k⟩,
    fun n => ⟨n, produce n⟩⟩, fun i j h => (c_conv_iff _ _).mp
      ((project i).symm.trans ((under D h).trans (project j))),
    ⟨D, by simp [D, T, Closed, Fresh], ?_, ?_⟩, ?_⟩
  · rintro M ⟨_, i, hm⟩
    exact ⟨i, (under D hm).trans (project i)⟩
  · rintro M N ⟨_, i, hm⟩ ⟨_, j, hn⟩
    refine ⟨fun h => ?_, under D⟩
    have eq := (c_conv_iff _ _).mp (((under D hm).trans (project i)).symm.trans
      (h.trans ((under D hn).trans (project j))))
    subst j
    exact hm.trans hn.symm
  · rintro ⟨d, hd, eq⟩
    have mem : betaRange tag (tag 0) := ⟨closed _, 0, .refl _⟩
    rw [← eq] at mem
    obtain ⟨i, hi⟩ := mem.2
    exact noNormalTag _ (hd.normal i) hi

#print axioms roundTrip
#print axioms streamValues
#print axioms streamEnum
#print axioms badLabels
#print axioms twiceCode
#print axioms exactHits
#print axioms twiceClosed
#print axioms lateHits
#print axioms hostileOrder
#print axioms splitWitnesses
#print axioms rawImpossible
#print axioms oneClass
#print axioms outsideNormalScope
end Review
