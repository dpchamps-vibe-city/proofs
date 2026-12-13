import Submission.FirstHit
import Mathlib.Tactic.DeriveCountable

/-! Independent probes. Only the *definitions* of the submitted terms are used,
not `firstHit`, the target or any of the submitted conversion lemmas. -/
namespace DeltaReview
open Tronci Tronci.Term StatmanBarendregt FirstHit

private theorem arg (f : Term) {x y : Term} (h : Conv x y) : Conv (f ⬝ x) (f ⬝ y) :=
  h.map (app f) (Beta.appR f)

private theorem feed {f g : Term} (h : Conv f g) (x : Term) : Conv (f ⬝ x) (g ⬝ x) :=
  h.map (· ⬝ x) (Beta.appL x)

private theorem yes (x y : Term) : Conv (T ⬝ x ⬝ y) x := by
  apply Conv.trans (Beta.appL y (.root (lam (var 1)) x)).conv
  have e := (Beta.root (x.rename Nat.succ) y).conv
  rwa [inst_shift] at e

private theorem no (x y : Term) : Conv (F ⬝ x ⬝ y) y :=
  (Beta.appL y (.root (lam (var 0)) x)).conv.trans (Beta.root (var 0) y).conv

private theorem rise (k : Nat) : Conv (cs ⬝ c k) (c (k+1)) := by
  unfold cs
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, up, single, (c_closed k).rename]
  exact (c_iter k (var 1) (var 0)).map (fun t => lam (lam (var 1 ⬝ t)))
    (fun e => .lam (.lam (.appR _ e)))

variable {Δ E M : Term} {d : Nat → Term}

private theorem closedH (hΔ : Δ.Closed) (he : E.Closed) : (H Δ E).Closed := by
  intro i
  simp [H, θ, G, B, cs, Fresh, hΔ _, he _]

-- Check the branch polarity, actual successor, and fixed point from their syntax.
private theorem step (hΔ : Δ.Closed) (he : E.Closed) (hm : M.Closed) (j : Nat)
    {b : Term} (hb : b.Closed) (test : Conv (Δ ⬝ (E ⬝ c j) ⬝ M) b) :
    Conv (H Δ E ⬝ M ⬝ c j) (b ⬝ c j ⬝ (H Δ E ⬝ M ⬝ c (j+1))) := by
  have roll : Conv (H Δ E) (G Δ E ⬝ H Δ E) :=
    (Beta.appL (G Δ E) (.root _ _)).conv.trans (Beta.root _ _).conv
  have hh := closedH hΔ he
  have bs : B.Closed := by simp [B, Closed, Fresh]
  have ss : cs.Closed := by simp [cs, Closed, Fresh]
  apply Conv.trans (feed (feed roll M) (c j))
  unfold G
  apply Conv.trans (Beta.appL _ (.appL _ (.root _ _))).conv
  simp only [inst, subst, up, single, rename, bs.subst, ss.subst, hΔ.subst, he.subst, hh.rename]
  apply Conv.trans (Beta.appL _ (.root _ _)).conv
  simp only [inst, subst, up, single, bs.subst, ss.subst, hΔ.subst, he.subst, hh.subst, hm.rename]
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, bs.subst, ss.subst, hΔ.subst, he.subst, hh.subst, hm.subst]
  apply Conv.trans (feed (feed (arg B test) _) _)
  unfold B
  apply Conv.trans (Beta.appL _ (.appL _ (.root _ _))).conv
  simp only [inst, subst, up, single, rename, hb.rename]
  apply Conv.trans (Beta.appL _ (.root _ _)).conv
  simp only [inst, subst, up, single, hb.subst, (c_closed j).rename]
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, hb.subst, (c_closed j).subst]
  exact arg _ (arg _ (rise j))

-- Walk *forward* over an arbitrary finite prefix of failures. No assumption on
-- anything after the hit; in particular no need to normalize the discarded tail.
private theorem walk (hΔ : Δ.Closed) (he : E.Closed) (hm : M.Closed) (k : Nat)
    (hit : Conv (Δ ⬝ (E ⬝ c k) ⬝ M) T)
    (miss : ∀ j < k, Conv (Δ ⬝ (E ⬝ c j) ⬝ M) F) : Conv (D Δ E ⬝ M) (c k) := by
  have prefixRun (j : Nat) (hj : j ≤ k) : Conv (D Δ E ⬝ M) (H Δ E ⬝ M ⬝ c j) := by
    induction j with
    | zero =>
      unfold D
      apply Conv.trans (Beta.root _ _).conv
      simp only [inst, subst, single, (closedH hΔ he).subst, (c_closed 0).subst]
      exact .refl _
    | succ j ih =>
      have e := step hΔ he hm j (by simp [F, Closed, Fresh]) (miss j hj)
      exact (ih (Nat.le_of_succ_le hj)).trans (e.trans (no _ _))
  have e := step hΔ he hm k (by simp [T, Closed, Fresh]) hit
  exact (prefixRun k le_rfl).trans (e.trans (yes _ _))

/-- Stronger than the exported existential: actual D, any closed presentation,
least β-hit, no intermediate function assigning presentation indices to outputs. -/
theorem minimum (hd : IsNormalFamily d) (he : IsEnumerator d E)
    (hΔ : IsDiscriminator d Δ) (hm : betaRange d M) :
    ∃ k, Conv (D Δ E ⬝ M) (c k) ∧ Conv (E ⬝ c k) M ∧ ∀ j < k, ¬ Conv (E ⬝ c j) M := by
  obtain ⟨n, hn⟩ := hm.2
  obtain ⟨k, hk⟩ := he.2.2 n
  have test (j : Nat) := ((discriminator_iff hd Δ).mp hΔ).2 (E ⬝ c j) M
    ⟨fun i => ⟨he.1 i, c_closed j i⟩, he.2.1 j⟩ hm
  have hit : Conv (E ⬝ c k) M := hk.trans hn.symm
  clear hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j < k, Conv (E ⬝ c j) M
    · obtain ⟨j, hj, h'⟩ := h
      exact ih j hj h'
    · have earlier (j) (hj : j < k) (e : Conv (E ⬝ c j) M) := h ⟨j, hj, e⟩
      exact ⟨k, walk hΔ.1 he.1 hm.1 k ((test k).1 hit)
        (fun j hj => (test j).2 (earlier j hj)), hit, earlier⟩

/-- Attack a collision directly on V: E is a left inverse of the actual D there. -/
theorem uniform (hd : IsNormalFamily d) (he : IsEnumerator d E)
    (hΔ : IsDiscriminator d Δ) : IsSeparator d (D Δ E) := by
  have back (x) (hx : betaRange d x) : Conv (E ⬝ (D Δ E ⬝ x)) x := by
    obtain ⟨k, out, hit, _⟩ := minimum hd he hΔ hx
    exact (arg E out).trans hit
  apply (isSeparator_iff hd _).mpr
  refine ⟨fun i => ⟨⟨closedH hΔ.1 he.1 (i+1), Nat.zero_ne_add_one i⟩, c_closed 0 _⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, out, _⟩ := minimum hd he hΔ hx
    exact ⟨k, out⟩
  · intro x y hx hy
    exact ⟨fun e => (back x hx).symm.trans ((arg E e).trans (back y hy)), arg _⟩

/-! All premises at once: Church numerals in an arbitrary order. Construct the
actual closed comparison term, including truncated subtraction, from scratch. -/
private theorem normals : IsNormalFamily c := by
  refine ⟨?_, c_closed, fun {i j} e => (c_conv_iff i j).mp (e ▸ .refl _)⟩
  intro n
  suffices (iter (var 1) (var 0) n).Normal by
    intro _ h
    cases h with | lam h => cases h with | lam h => exact this _ h
  induction n with
  | zero => intro _ h; cases h
  | succ n ih =>
    intro _ h
    cases h with
    | appL _ e => cases e
    | appR _ e => exact ih _ e

private def push := lam (lam (var 0 ⬝ (var 1 ⬝ cs)))
private def prev := lam (var 0 ⬝ push ⬝ lam (c 0) ⬝ lam (var 0))
private def zeroQ := lam (var 0 ⬝ lam F ⬝ T)
private def leQ := lam (lam (zeroQ ⬝ (var 0 ⬝ prev ⬝ var 1)))
def delta := lam (lam (leQ ⬝ var 1 ⬝ var 0 ⬝ (leQ ⬝ var 0 ⬝ var 1) ⬝ F))

private theorem prevClosed : prev.Closed := by
  simp [prev, push, cs, c, iter, Closed, Fresh]

private theorem down (k : Nat) : Conv (prev ⬝ c k) (c (k-1)) := by
  have pass (a b : Term) : Conv (push ⬝ a ⬝ b) (b ⬝ (a ⬝ cs)) := by
    unfold push
    apply Conv.trans (Beta.appL _ (.root _ _)).conv
    apply Conv.trans (Beta.root _ _).conv
    change Conv (b ⬝ ((a.rename Nat.succ).inst b ⬝ cs)) _
    rw [inst_shift]; exact .refl _
  have count (n) : Conv (iter push (lam (c 0)) n ⬝ cs) (c n) := by
    induction n with
    | zero => exact (Beta.root (c 0) cs).conv
    | succ n ih => exact (pass _ cs).trans ((arg cs ih).trans (rise n))
  unfold prev
  apply Conv.trans (Beta.root _ _).conv
  apply Conv.trans (feed (c_iter k push (lam (c 0))) (lam (var 0)))
  cases k with
  | zero => exact (Beta.root (c 0) _).conv
  | succ n => exact (pass _ _).trans ((Beta.root (var 0) _).conv.trans (count n))

private theorem subtract (k r : Nat) : Conv (c r ⬝ prev ⬝ c k) (c (k-r)) := by
  apply Conv.trans (c_iter r prev (c k))
  induction r with
  | zero => exact .refl _
  | succ r ih =>
    rw [← Nat.sub_sub]
    exact (arg prev ih).trans (down _)

private theorem zeroRun (n : Nat) : Conv (zeroQ ⬝ c n) (if n = 0 then T else F) := by
  unfold zeroQ
  apply Conv.trans (Beta.root _ _).conv
  apply Conv.trans (c_iter n (lam F) T)
  cases n with
  | zero => exact .refl _
  | succ n => exact (Beta.root F _).conv

private theorem leRun (m n : Nat) : Conv (leQ ⬝ c m ⬝ c n) (if m ≤ n then T else F) := by
  unfold leQ
  apply Conv.trans (Beta.appL _ (.root _ _)).conv
  apply Conv.trans (Beta.root _ _).conv
  change Conv (zeroQ ⬝ (c n ⬝ prev ⬝ ((c m).rename Nat.succ).inst (c n))) _
  rw [inst_shift]
  apply Conv.trans (arg zeroQ (subtract m n))
  simpa only [Nat.sub_eq_zero_iff_le] using zeroRun (m-n)

private theorem equality : IsDiscriminator c delta := by
  refine ⟨by simp [delta, leQ, zeroQ, T, F, Closed, Fresh, prevClosed _], ?_⟩
  intro m n
  unfold delta
  apply Conv.trans (Beta.appL _ (.root _ _)).conv
  apply Conv.trans (Beta.root _ _).conv
  let x := ((c m).rename Nat.succ).inst (c n)
  change Conv (leQ ⬝ x ⬝ c n ⬝ (leQ ⬝ c n ⬝ x) ⬝ F) _
  unfold x
  rw [inst_shift]
  apply Conv.trans (feed (feed (leRun m n) _) F)
  by_cases h : m ≤ n
  · rw [ite_eq_left h]
    apply Conv.trans (yes _ _)
    simpa only [show n ≤ m ↔ m = n by omega] using leRun n m
  · rw [ite_eq_right h, ite_eq_right (show m ≠ n by omega)]
    exact no _ _

/-- First r+1 entries are in the very same class. -/
def delay (r : Nat) := lam (c r ⬝ prev ⬝ var 0)

private theorem delayed (r k) : Conv (delay r ⬝ c k) (c (k-r)) := by
  unfold delay
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, (c_closed r).subst, prevClosed.subst]
  exact subtract k r

private theorem delaysClosed (r) : (delay r).Closed :=
  fun i => ⟨⟨c_closed r _, prevClosed _⟩, Nat.zero_ne_add_one i⟩

private theorem relabel {p : Nat → Nat} (hp : Function.Injective p) :
    IsNormalFamily (c ∘ p) ∧ IsDiscriminator (c ∘ p) delta := by
  refine ⟨⟨fun _ => normals.normal _, fun _ => c_closed _, normals.distinct.comp hp⟩,
    equality.1, fun m n => ?_⟩
  simpa only [Function.comp_apply, hp.eq_iff] using equality.2 (p m) (p n)

/-- Same E, Δ and D for *every* permutation p (for fixed delay). The returned
labels skip 1,..,r; the class at position zero in E may occur anywhere in d. -/
theorem stress (r : Nat) {p : Nat → Nat} (hp : Function.Bijective p) :
    IsNormalFamily (c ∘ p) ∧ IsEnumerator (c ∘ p) (delay r) ∧
    IsDiscriminator (c ∘ p) delta ∧ IsSeparator (c ∘ p) (D delta (delay r)) ∧
    ∀ n, Conv (D delta (delay r) ⬝ c (p n)) (c (if p n = 0 then 0 else p n + r)) := by
  obtain ⟨hd, hΔ⟩ := relabel hp.1
  have he : IsEnumerator (c ∘ p) (delay r) := by
    refine ⟨delaysClosed r, fun k => ?_, fun n => ?_⟩
    · obtain ⟨i, hi⟩ := hp.2 (k-r)
      exact ⟨i, by simpa only [Function.comp_apply, hi] using delayed r k⟩
    · exact ⟨p n + r, by simpa using delayed r (p n + r)⟩
  refine ⟨hd, he, hΔ, uniform hd he hΔ, fun n => ?_⟩
  obtain ⟨k, out, hit, miss⟩ := minimum hd he hΔ (M := c (p n)) ⟨c_closed _, n, .refl _⟩
  have diff := (c_conv_iff _ _).mp ((delayed r k).symm.trans hit)
  suffices k = (if p n = 0 then 0 else p n + r) by rwa [← this]
  split
  next h =>
    by_contra hk
    apply miss 0 (by omega)
    simpa [h] using delayed r 0
  next => omega

/-- Matching alone does not guarantee minimality. At delay 1, successor
satisfies both output clauses exported by firstHit but misses the first zero. -/
theorem nonminimal : cs.Closed ∧ (∀ n, Conv (cs ⬝ c n) (c (n+1))) ∧
    (∀ n, Conv (delay 1 ⬝ c (n+1)) (c n)) ∧ Conv (delay 1 ⬝ c 0) (c 0) ∧
    ¬ Conv (cs ⬝ c 0) (D delta (delay 1) ⬝ c 0) := by
  refine ⟨by simp [cs, Closed, Fresh], rise, fun n => by simpa using delayed 1 (n+1),
    delayed 1 0, fun e => ?_⟩
  have out := (stress 1 Function.bijective_id).2.2.2.2 0
  exact Nat.one_ne_zero ((c_conv_iff 1 0).mp ((rise 0).symm.trans (e.trans out)))

deriving instance Countable for Tronci.Term

/-- Diagonalize against the stronger conclusion 'return the supplied index'
and against the hidden premise 'enumerate in that order', even for open terms. -/
theorem impossibleOrder : ∃ p : Nat → Nat, Function.Bijective p ∧
    (∀ A : Term, ¬ ∀ n, Conv (A ⬝ c n) (c (p n))) ∧
    (∀ Q : Term, ¬ ∀ n, Conv (Q ⬝ c (p n)) (c n)) := by
  classical
  have : Nonempty Term := ⟨F⟩
  obtain ⟨t, ht⟩ := exists_surjective_nat Term
  let swap (i) := Conv (t i ⬝ c (2*i)) (c (2*i))
  let p (n : Nat) := if swap (n/2) then 2*(n/2) + 1 - n%2 else n
  have inv : Function.Involutive p := by
    intro n
    have same : p n / 2 = n / 2 := by unfold p; split <;> omega
    change (if swap (p n / 2) then 2*(p n / 2) + 1 - p n % 2 else p n) = n
    rw [same]
    unfold p
    split <;> omega
  have forbid (A : Term) (run : ∀ n, Conv (A ⬝ c n) (c (p n))) : False := by
    obtain ⟨i, rfl⟩ := ht A
    have hz := run (2*i)
    have eq : p (2*i) = if swap i then 2*i+1 else 2*i := by
      unfold p
      rw [show 2*i/2 = i by omega]
      split <;> omega
    rw [eq] at hz
    split at hz
    next b => exact Nat.ne_of_lt (Nat.lt_succ_self _) ((c_conv_iff _ _).mp (Conv.trans (Conv.symm b) hz))
    next b => exact b hz
  refine ⟨p, inv.bijective, forbid, fun Q run => forbid Q (fun n => ?_)⟩
  simpa only [inv n] using run (p n)

private theorem collision {Q : Term} (hq : IsSeparator d Q) {m n : Nat}
    (ne : m ≠ n) (e : Conv (Q ⬝ d m) (Q ⬝ d n)) : False := by
  obtain ⟨_, label, inj, out⟩ := hq
  exact ne (inj ((c_conv_iff _ _).mp ((out m).symm.trans (e.trans (out n)))))

/-- Literal stop-on-F in (5) would already force this incompatible behavior
at position 0. The witnesses can be chosen for *every* valid enumeration. -/
theorem polarity (he : IsEnumerator d E)
    (hΔ : IsDiscriminator d Δ) :
    ¬ ∃ Q, IsSeparator d Q ∧ ∀ n, Conv (Δ ⬝ (E ⬝ c 0) ⬝ d n) F → Conv (Q ⬝ d n) (c 0) := by
  rintro ⟨Q, hQ, stop⟩
  obtain ⟨a, ha⟩ := he.2.1 0
  have out (i) (hi : a ≠ i) := stop i ((feed (arg Δ ha) (d i)).trans
    (by simpa only [ite_eq_right hi] using hΔ.2 a i : Conv (Δ ⬝ d a ⬝ d i) F))
  have bad := (out (a+1) (by omega)).trans (out (a+2) (by omega)).symm
  exact collision hQ (by omega) bad

-- Omit just zero: the test never hits for that input (not a claim about reduction strategy).
theorem omitted : cs.Closed ∧ (∀ k, Conv (cs ⬝ c k) (c (k+1))) ∧
    ¬ IsEnumerator c cs ∧ ∀ k, Conv (delta ⬝ (cs ⬝ c k) ⬝ c 0) F := by
  refine ⟨by simp [cs, Closed, Fresh], rise, not_enumerator_of_missed normals rise, fun k => ?_⟩
  exact (feed (arg delta (rise k)) (c 0)).trans (by simpa using equality.2 (k+1) 0)

-- Positive numerals only. The test is entitled to lie on zero.
def trapZero := lam (lam (zeroQ ⬝ var 1 ⬝ T ⬝ (delta ⬝ var 1 ⬝ var 0)))

theorem junk : IsNormalFamily (c ∘ Nat.succ) ∧ IsDiscriminator (c ∘ Nat.succ) trapZero ∧
    (delay 0).Closed ∧ (∀ n, ∃ k, Conv (delay 0 ⬝ c k) (c (n+1))) ∧
    ¬ IsEnumerator (c ∘ Nat.succ) (delay 0) ∧
    ¬ IsSeparator (c ∘ Nat.succ) (D trapZero (delay 0)) := by
  obtain ⟨hd, hΔ⟩ := relabel (p := Nat.succ) (fun _ _ h => Nat.succ.inj h)
  have run (m n : Nat) : Conv (trapZero ⬝ c m ⬝ c n)
      ((if m = 0 then T else F) ⬝ T ⬝ (delta ⬝ c m ⬝ c n)) := by
    unfold trapZero
    apply Conv.trans (Beta.appL _ (.root _ _)).conv
    apply Conv.trans (Beta.root _ _).conv
    let x := ((c m).rename Nat.succ).inst (c n)
    change Conv (zeroQ ⬝ x ⬝ T ⬝ (delta ⬝ x ⬝ c n)) _
    unfold x
    rw [inst_shift]
    exact feed (feed (zeroRun m) _) _
  have valid : IsDiscriminator (c ∘ Nat.succ) trapZero := by
    refine ⟨by simp [trapZero, zeroQ, T, F, Closed, Fresh, equality.1 _], fun m n => ?_⟩
    exact (run (m+1) (n+1)).trans ((no _ _).trans (hΔ.2 m n))
  refine ⟨hd, valid, delaysClosed _, fun n => ⟨n+1, delayed 0 _⟩, ?_, ?_⟩
  · intro h
    obtain ⟨n, hn⟩ := h.2.1 0
    exact Nat.zero_ne_add_one n ((c_conv_iff 0 (n+1)).mp ((delayed 0 0).symm.trans hn))
  · intro hQ
    have stop (n : Nat) : Conv (D trapZero (delay 0) ⬝ c (n+1)) (c 0) := by
      apply walk valid.1 (delaysClosed _) (c_closed _)
      · exact (feed (arg _ (delayed 0 0)) _).trans ((run 0 _).trans (yes _ _))
      · intro j hj; omega
    exact collision hQ Nat.zero_ne_one ((stop 0).trans (stop 1).symm)

#print axioms DeltaReview.minimum
#print axioms DeltaReview.uniform
#print axioms DeltaReview.stress
#print axioms DeltaReview.nonminimal
#print axioms DeltaReview.impossibleOrder
#print axioms DeltaReview.polarity
#print axioms DeltaReview.omitted
#print axioms DeltaReview.junk
end DeltaReview
