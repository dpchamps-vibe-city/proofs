import Support.StatmanBarendregt
import Mathlib.Tactic.DeriveCountable

/-! Independent stress test. No imports from Submission. Let the answer vary
with the input, even allow open answers, but bound their tree size per class.
Test only closed presentations and one observer. -/
namespace SizeTest
open Tronci Tronci.Term StatmanBarendregt

def nodes : Term → Nat
  | var _ => 1
  | lam x => nodes x + 1
  | app x y => nodes x + nodes y + 1

def Answers (O θ u : Term) := HeadRed (O ⬝ θ ⬝ var 0) (var 0 ⬝ u)

def BoundedAt (O t : Term) : Prop :=
  ∃ n, ∀ θ : Term, θ.Closed → Conv θ t → ∃ u, nodes u ≤ n ∧ Conv u t ∧ Answers O θ u

theorem necessary {d : Nat → Term} {O : Term} (h : IsStorageOperator d O) (i : Nat) :
    BoundedAt O (d i) := by
  obtain ⟨u, _, hu, run⟩ := h.2 i
  exact ⟨nodes u, fun θ hc e => ⟨u, le_rfl, hu, run θ e 0 (hc 0)⟩⟩

/-- Dropping just the bound lets one closed program serve every class. -/
theorem unbounded_control : passThrough.Closed ∧ ∀ t θ : Term, θ.Closed → Conv θ t →
    ∃ u, Conv u t ∧ Answers passThrough θ u :=
  ⟨passThrough_conv.1, fun _ θ _ e => ⟨θ, e, passThrough_headRed θ (var 0)⟩⟩

/-- Only testing normal inputs would even allow exact fixed answers. -/
theorem normal_control {d : Nat → Term} (hd : IsNormalFamily d) :
    passThrough.Closed ∧ ∀ i, ∃ u : Term, u.Closed ∧ Conv u (d i) ∧
      ∀ θ : Term, θ.Normal → Conv θ (d i) → ∀ f : Nat, θ.Fresh f →
        HeadRed (passThrough ⬝ θ ⬝ var f) (var f ⬝ u) := by
  refine ⟨passThrough_conv.1, fun i => ⟨d i, hd.closed i, .refl _, ?_⟩⟩
  intro θ hn e f _
  rw [e.eq_of_normal hn (hd.normal i)]
  exact passThrough_headRed _ _

/-- Compare two runs. Any unconsumed discrepancy on the left contains a
closed inert argument too big to fit the proposed answer budget. -/
inductive Link (n : Nat) : Term → Term → Prop
  | v (i : Nat) : Link n (var i) (var i)
  | l {a b} : Link n a b → Link n (lam a) (lam b)
  | a {p q x y} : Link n p q → Link n x y → Link n (p ⬝ x) (q ⬝ y)
  | gap {p q m} : Link n p q → m.Closed → n < nodes m →
      Link n (lam (p.rename Nat.succ) ⬝ m) (lam (q.rename Nat.succ ⬝ var 0))

namespace Link
variable {n : Nat} {a b c : Term}

theorem same (x : Term) : Link n x x := by
  induction x with
  | var => exact .v _
  | lam _ ih => exact .l ih
  | app _ _ i j => exact .a i j

theorem small (r : Link n a b) (e : nodes a ≤ n) : a = b := by
  induction r with
  | v => rfl
  | l _ ih => rw [nodes] at e; exact congrArg lam (ih (by omega))
  | a _ _ i j => rw [nodes] at e; exact congrArg₂ app (i (by omega)) (j (by omega))
  | gap => rw [nodes] at e; omega

theorem shift (r : Link n a b) (ρ : Nat → Nat) : Link n (a.rename ρ) (b.rename ρ) := by
  induction r generalizing ρ with
  | v => exact .v _
  | l _ ih => exact .l (ih _)
  | a _ _ i j => exact .a (i _) (j _)
  | gap _ hc big ih =>
    simpa only [rename, hc.rename, rename_rename, upRen] using (ih ρ).gap hc big

theorem plug (r : Link n a b) {σ ξ : Nat → Term} (h : ∀ i, Link n (σ i) (ξ i)) :
    Link n (a.subst σ) (b.subst ξ) := by
  induction r generalizing σ ξ with
  | v => exact h _
  | l _ ih =>
    apply Link.l
    apply ih (σ := up σ) (ξ := up ξ)
    rintro (_ | i)
    · exact .v 0
    · exact (h i).shift _
  | a _ _ i j => exact .a (i h) (j h)
  | gap _ hc big ih =>
    simpa only [Term.subst, hc.subst, subst_rename, rename_subst, up, rename] using
      (ih h).gap hc big

theorem follow (r : Link n a b) (s : SpineStep b c) : ∃ d, SpineStep a d ∧ Link n d c := by
  induction s generalizing a with
  | app _ _ ih =>
    cases r with | a p q =>
      obtain ⟨_, h, k⟩ := ih p
      exact ⟨_, .app _ h, .a k q⟩
  | root =>
    cases r with | a p q =>
      cases p with
      | l k =>
        refine ⟨_, .root _ _, k.plug (σ := single _) (ξ := single _) ?_⟩
        rintro (_ | i)
        · exact q
        · exact .v i
      | gap k _ _ =>
        refine ⟨_, .app _ (.root _ _), ?_⟩
        rw [inst_shift]
        simp only [Term.inst, Term.subst, subst_rename, subst_id, single]
        exact .a k q

/-- Track the alternative that the right-hand trace has entered a leading λ.
It can never leave that case, so it cannot explain an observed answer. -/
theorem trace (r : Link n a b) (h : HeadRed b c) :
    (∃ x, c = lam x) ∨ ∃ d, HeadRed a d ∧ Link n d c := by
  induction h with
  | refl => exact .inr ⟨_, .refl, r⟩
  | tail _ s ih =>
    cases s with
    | lam => exact .inl ⟨_, rfl⟩
    | spine k =>
      rcases ih with ⟨_, e⟩ | ⟨_, t, u⟩
      · rw [e] at k; cases k
      obtain ⟨_, v, w⟩ := u.follow k
      exact .inr ⟨_, t.trans v.headRed, w⟩

theorem agree {O s t u v : Term} (r : Link n s t) (hu : Answers O s u)
    (hv : Answers O t v) (bound : nodes u ≤ n) : u = v := by
  have runs := ((same O).a r).a (.v 0)
  rcases runs.trace hv with ⟨_, e⟩ | ⟨_, h, k⟩
  · contradiction
  cases k with | a p q =>
    cases p
    have eq := HeadRed.output_unique hu h
    exact eq.trans (q.small (eq ▸ bound))
end Link

def box (i : Nat) (p : Term) := lam (var 0 ⬝ c i ⬝ p)
def short (i : Nat) := box i (lam (var 0))
def long (i : Nat) := box i (c 1)

theorem box_closed (i : Nat) {p : Term} (hp : p.Closed) : (box i p).Closed :=
  fun f => ⟨⟨Nat.zero_ne_add_one f, c_closed i _⟩, hp _⟩

theorem box_normal (i : Nat) {p : Term} (hp : p.Normal) : (box i p).Normal := by
  have hi : (iter (var 1) (var 0) i).Normal := by
    induction i with
    | zero => intro _ e; cases e
    | succ _ ih =>
      intro _ e
      cases e with
      | appL _ h => cases h
      | appR _ h => exact ih _ h
  intro _ e
  cases e with | lam e => cases e with
    | appR _ h => exact hp _ h
    | appL _ h => cases h with
      | appL _ k => cases k
      | appR _ k => cases k with | lam k => cases k with | lam k => exact hi _ k

theorem choices (i : Nat) :
    ((short i).Closed ∧ (short i).Normal) ∧ ((long i).Closed ∧ (long i).Normal) := by
  refine ⟨⟨box_closed i (fun f => Nat.zero_ne_add_one f), box_normal i ?_⟩,
    ⟨box_closed i (c_closed 1), box_normal i ?_⟩⟩
  · intro _ e; cases e with | lam e => cases e
  · intro _ e
    cases e with | lam e => cases e with | lam e => cases e with
      | appL _ k | appR _ k => cases k

theorem large (n : Nat) : ∃ m : Term, m.Closed ∧ n < nodes m := by
  induction n with
  | zero => exact ⟨lam (var 0), fun f => Nat.zero_ne_add_one f, by decide⟩
  | succ _ ih =>
    obtain ⟨m, h, e⟩ := ih
    exact ⟨lam m, fun f => h (f+1), Nat.succ_lt_succ e⟩

/-- Just one correct run on the expanded form rules out even a size bound on
answers on the short form. No closure of the candidate or the answers used. -/
theorem obstruction {O v : Term} (i : Nat) (answer : Answers O (long i) v)
    (ok : Conv v (long i)) : ¬ BoundedAt O (short i) := by
  rintro ⟨n, h⟩
  obtain ⟨m, hc, big⟩ := large n
  let θ := box i (lam (lam (var 1) ⬝ m))
  have closed : θ.Closed := box_closed i (fun f => ⟨by simp [Fresh], hc _⟩)
  have e : Conv θ (short i) :=
    (Beta.lam (.appR (var 0 ⬝ c i) (.lam (.root (var 1) m)))).conv
  have r : Link n θ (long i) := .l (.a (.same _) (.l (.gap (.v 0) hc big)))
  obtain ⟨u, bound, hu, run⟩ := h θ closed e
  have eq := r.agree run answer bound
  have wrong := hu.symm.trans (eq.symm ▸ ok)
  cases (app.inj (lam.inj (wrong.eq_of_normal (choices i).1.2 (choices i).2.2))).2

/-! Independently compare the very same Church tags. Fold the first into a
unary test and the second into a Scott number. No predecessor or subtraction. -/

def start := lam (var 0 ⬝ T ⬝ lam F)
def next := lam (lam (var 0 ⬝ F ⬝ var 1))
def tick := lam (lam (lam (var 0 ⬝ var 2)))
def test (i : Nat) := iter next start i
def num (j : Nat) := iter tick T j

theorem yes (a b : Term) : Conv (T ⬝ a ⬝ b) a := by
  have h : Conv (T ⬝ a ⬝ b) ((a.rename Nat.succ).inst b) :=
    (Beta.appL b (.root _ _)).conv.trans (Beta.root _ _).conv
  rwa [inst_shift] at h

theorem case_succ (j : Nat) (a b : Term) :
    Conv (num (j+1) ⬝ a ⬝ b) (b ⬝ num j) := by
  have closed : (num j).Closed := by
    induction j with
    | zero => simp [num, iter, T, Closed, Fresh]
    | succ _ ih => exact fun i => ⟨by simp [tick, Fresh], ih i⟩
  change Conv (tick ⬝ num j ⬝ a ⬝ b) _
  apply Conv.trans (Beta.appL b (.appL a (.root _ _))).conv
  simp only [inst, Term.subst, up, single, closed.rename]
  apply Conv.trans (Beta.appL b (.root _ _)).conv
  simp only [inst, Term.subst, up, closed.subst]
  simpa only [inst, Term.subst, single, closed.subst] using (Beta.root (var 0 ⬝ num j) b).conv

theorem next_test (i : Nat) (x : Term) : Conv (test (i+1) ⬝ x) (x ⬝ F ⬝ test i) := by
  have h : Conv (next ⬝ test i ⬝ x) (x ⬝ F ⬝ ((test i).rename Nat.succ).inst x) :=
    (Beta.appL x (.root _ _)).conv.trans (Beta.root _ _).conv
  rwa [inst_shift] at h

theorem compare_tags (i j : Nat) : Conv (test i ⬝ num j) (if i = j then T else F) := by
  induction i generalizing j with
  | zero =>
    have e : Conv (start ⬝ num j) (num j ⬝ T ⬝ lam F) := (Beta.root _ _).conv
    apply e.trans
    cases j with
    | zero => exact yes _ _
    | succ j => exact (case_succ j _ _).trans (Beta.root _ _).conv
  | succ i ih =>
    apply (next_test i _).trans
    cases j with
    | zero => exact yes _ _
    | succ j =>
      simp only [Nat.add_right_cancel_iff]
      exact (case_succ j _ _).trans (ih j)

def delta := lam (lam (var 1 ⬝ T ⬝ next ⬝ start ⬝ (var 0 ⬝ T ⬝ tick ⬝ T)))

theorem project (i : Nat) {p : Term} (hp : p.Closed) : Conv (box i p ⬝ T) (c i) := by
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, Term.subst, single, (c_closed i).subst, hp.subst]
  exact yes _ _

theorem run_delta {x y : Term} {i j : Nat} (hx : Conv (x ⬝ T) (c i))
    (hy : Conv (y ⬝ T) (c j)) : Conv (delta ⬝ x ⬝ y) (if i = j then T else F) := by
  have h : Conv (delta ⬝ x ⬝ y)
      ((x.rename Nat.succ).inst y ⬝ T ⬝ next ⬝ start ⬝ (y ⬝ T ⬝ tick ⬝ T)) :=
    (Beta.appL y (.root _ _)).conv.trans (Beta.root _ _).conv
  rw [inst_shift] at h
  have l : Conv (x ⬝ T ⬝ next ⬝ start) (test i) :=
    (hx.map (· ⬝ next ⬝ start) (fun e => .appL _ (.appL _ e))).trans (c_iter i _ _)
  have r : Conv (y ⬝ T ⬝ tick ⬝ T) (num j) :=
    (hy.map (· ⬝ tick ⬝ T) (fun e => .appL _ (.appL _ e))).trans (c_iter j _ _)
  exact h.trans ((l.map (· ⬝ _) (Beta.appL _)).trans
    ((r.map (app _) (Beta.appR _)).trans (compare_tags i j)))

theorem collision (i : Nat) : ¬ Conv (short i) (long i) ∧ Conv (delta ⬝ short i ⬝ long i) T := by
  constructor
  · intro h
    cases (app.inj (lam.inj (h.eq_of_normal (choices i).1.2 (choices i).2.2))).2
  · simpa [short, long] using run_delta (project i (p := lam (var 0)) (fun f => Nat.zero_ne_add_one f))
      (project i (c_closed 1))

theorem transversal {d : Nat → Term} (pick : ∀ i, d i = short i ∨ d i = long i) :
    IsNormalFamily d ∧ IsDiscriminator d delta := by
  have facts (i : Nat) : ((d i).Closed ∧ (d i).Normal) ∧ Conv (d i ⬝ T) (c i) := by
    rcases pick i with e | e <;> rw [e]
    · exact ⟨(choices i).1, project i (fun f => Nat.zero_ne_add_one f)⟩
    · exact ⟨(choices i).2, project i (c_closed 1)⟩
  refine ⟨⟨fun i => (facts i).1.2, fun i => (facts i).1.1, ?_⟩,
    ⟨by simp [delta, next, start, tick, Closed, Fresh, T, F],
      fun i j => run_delta (facts i).2 (facts j).2⟩⟩
  intro i j h
  exact (c_conv_iff i j).mp ((facts i).2.symm.trans (h.symm ▸ (facts j).2))

/-! Use an injection, not a listing. Leave unassigned tags short. -/
deriving instance Countable for Tronci.Term

theorem counterexample : ∃ d, IsNormalFamily d ∧ IsDiscriminator d delta ∧
    (∀ O, ∃ i, ¬ BoundedAt O (d i)) ∧ ¬ HasStorageOperator d := by
  classical
  obtain ⟨code, inj⟩ := exists_injective_nat Term
  let d (i : Nat) := if ∃ O, code O = i ∧ BoundedAt O (short i) then long i else short i
  have pick (i) : d i = short i ∨ d i = long i := by
    unfold d
    split <;> simp
  have fail (O : Term) : ¬ BoundedAt O (d (code O)) := by
    unfold d
    split
    · rename_i hit
      obtain ⟨P, eq, small⟩ := hit
      obtain rfl := inj eq
      rintro ⟨_, run⟩
      obtain ⟨_, _, ok, a⟩ := run _ (choices _).2.1 (.refl _)
      exact obstruction _ a ok small
    · rename_i miss
      exact fun h => miss ⟨O, rfl, h⟩
  exact ⟨d, (transversal pick).1, (transversal pick).2, fun O => ⟨_, fail O⟩,
    fun ⟨O, h⟩ => fail O (necessary h _)⟩

theorem exact_claim : ∃ d : Nat → Term, IsNormalFamily d ∧
    (∃ Δ, IsDiscriminator d Δ) ∧ ¬ HasStorageOperator d := by
  obtain ⟨d, hd, deltaOK, _, no⟩ := counterexample
  exact ⟨d, hd, ⟨_, deltaOK⟩, no⟩

/-! Positive control: fix the payload instead of diagonalizing. Proper
storage on all presentations is now possible for the entire infinite column.
Read the tag with the proper Church operator from Support (base-first); wrap
its fixed answer in a closed term that exchanges arguments and rebuilds the box. -/

def buildBox (p : Term) := lam (lam (var 0 ⬝ (flipArgs ⬝ var 1) ⬝ p))

def wrap (O G : Term) :=
  lam (lam (O ⬝ (flipArgs ⬝ (var 1 ⬝ T)) ⬝ lam (var 1 ⬝ (G ⬝ var 0))))

theorem fixed_column {p : Term} (hp : p.Closed) : HasStorageOperator (fun i => box i p) := by
  obtain ⟨O, proper, _⟩ := Krivine.churchStore_expands_proper
  obtain ⟨co, read⟩ := (isStorageOperator_iff _ _).mp proper
  have cg : (buildBox p).Closed := fun f =>
    ⟨⟨Nat.zero_ne_add_one _, flipArgs_closed _, by simp [Fresh]⟩, hp _⟩
  refine ⟨wrap O (buildBox p), ?_, fun i => ?_⟩
  · intro f
    simp only [wrap, Fresh]
    exact ⟨⟨co _, flipArgs_closed _, by simp, by simp [T, Fresh]⟩, by simp, cg _, by simp⟩
  obtain ⟨u, cu, hu, run⟩ := read i
  refine ⟨buildBox p ⬝ u, fun f => ⟨cg f, cu f⟩, ?_, fun θ hθ f _ => ?_⟩
  · have conv := (hu.map (app flipArgs) (Beta.appR _)).trans (flip_church i)
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, Term.subst, up, single, flipArgs_closed.subst, hp.subst, cu.rename]
    exact conv.map (fun t => lam (var 0 ⬝ t ⬝ p)) (fun e => .lam (.appL _ (.appR _ e)))
  · have tag := (hθ.map (· ⬝ T) (Beta.appL T)).trans (project i hp)
    have input := (tag.map (app flipArgs) (Beta.appR _)).trans (flip_c i)
    have rr := run _ input (lam (var (f+1) ⬝ (buildBox p ⬝ var 0)))
    apply HeadRed.trans (SpineStep.app _ (.root _ _)).headRed
    simp only [inst, Term.subst, up, single, co.subst, cg.subst, flipArgs_closed.subst, T]
    apply HeadRed.trans (SpineStep.root _ _).headRed
    simp only [inst, Term.subst, up, single, co.subst, cg.subst, flipArgs_closed.subst,
      subst_rename, subst_id, rename]
    apply rr.trans
    simpa only [inst, Term.subst, single, cg.subst] using
      (SpineStep.root (var (f+1) ⬝ (buildBox p ⬝ var 0)) u).headRed

theorem positive_control : IsNormalFamily short ∧ IsDiscriminator short delta ∧
    HasStorageOperator short := by
  obtain ⟨a, b⟩ := transversal (d := short) (fun _ => .inl rfl)
  exact ⟨a, b, fixed_column (p := lam (var 0)) (fun f => Nat.zero_ne_add_one f)⟩

#print axioms Krivine.churchStore_expands_proper
#print axioms fixed_column
#print axioms positive_control
#print axioms compare_tags
#print axioms run_delta
#print axioms collision
#print axioms transversal
#print axioms counterexample
#print axioms exact_claim
#print axioms necessary
#print axioms unbounded_control
#print axioms normal_control
#print axioms Link.small
#print axioms Link.plug
#print axioms Link.follow
#print axioms Link.trace
#print axioms Link.agree
#print axioms obstruction
end SizeTest
