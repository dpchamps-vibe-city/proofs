import Support.StatmanBarendregt

/-! A complete instance, without importing any submission. The family starts 1,0,2,3,...
but the λ-enumerator outputs 0,0,1,2,... in the base-first Church convention. -/
namespace Stress
open Tronci Term StatmanBarendregt

theorem arg (s : Term) {a b : Term} (h : Conv a b) : Conv (s ⬝ a) (s ⬝ b) :=
  h.map (app s) (Beta.appR s)

theorem fn {a b : Term} (h : Conv a b) (s : Term) : Conv (a ⬝ s) (b ⬝ s) :=
  h.map (· ⬝ s) (Beta.appL s)

def swap : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n+2 => n+2

theorem twice (n : Nat) : swap (swap n) = n := by
  rcases n with _ | _ | n <;> rfl

def family (n : Nat) := church (swap n)

theorem normal : IsNormalFamily family :=
  ⟨fun _ => church_normal _, fun _ => church_closed _, fun m n h =>
   (twice m).symm.trans ((congrArg swap (church_injective h)).trans (twice n))⟩

-- Delayed iteration. The final argument chooses either the current value
-- (successor) or its predecessor truncated at zero (identity).
def z := lam (church 0)
def s := lam (lam (var 0 ⬝ (var 1 ⬝ churchSucc)))
def i := lam (var 0)
def enumTerm := lam (var 0 ⬝ s ⬝ z ⬝ i)
def predTerm := lam (var 0 ⬝ z ⬝ s ⬝ i)

theorem advance (x y : Term) : Conv (s ⬝ x ⬝ y) (y ⬝ (x ⬝ churchSucc)) := by
  apply Conv.trans (Beta.appL y (.root _ _)).conv
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, Term.subst, up, single, subst_rename, subst_id, church_successor.1.subst]
  exact .refl _

theorem count (n : Nat) : Conv (iter s z n ⬝ churchSucc) (church n) := by
  induction n with
  | zero => exact (Beta.root _ _).conv
  | succ n ih => exact (advance _ _).trans ((arg churchSucc ih).trans (church_successor.2 n))

theorem lag (k : Nat) : Conv (iter s z k ⬝ i) (church (k-1)) := by
  cases k with
  | zero => exact (Beta.root _ _).conv
  | succ k => exact (advance _ _).trans ((Beta.root (var 0) _).conv.trans (count k))

theorem enum_run (k : Nat) : Conv (enumTerm ⬝ c k) (church (k-1)) :=
  (Beta.root _ _).conv.trans ((fn (c_iter k s z) i).trans (lag k))

theorem pred_run (k : Nat) : Conv (predTerm ⬝ church k) (church (k-1)) :=
  (Beta.root _ _).conv.trans ((fn (church_headRed k z s).conv i).trans (lag k))

theorem enum_ok : IsEnumerator family enumTerm := by
  refine ⟨by simp [enumTerm, z, s, i, Closed, Fresh, churchSucc, church, iter], ?_, ?_⟩
  · exact fun k => ⟨swap (k-1), by unfold family; rw [twice]; exact enum_run k⟩
  · exact fun n => ⟨swap n + 1, enum_run _⟩

theorem repeated : Conv (enumTerm ⬝ c 0) (family 1) ∧ Conv (enumTerm ⬝ c 1) (family 1) ∧
    Conv (enumTerm ⬝ c 2) (family 0) ∧ ¬ Conv (enumTerm ⬝ c 0) (family 0) :=
  ⟨enum_run 0, enum_run 1, enum_run 2,
    fun h => Nat.one_ne_zero ((normal.conv_iff 1 0).mp ((enum_run 0).symm.trans h))⟩

-- One *closed λ-term* implementing equality by two truncated subtractions.
def test (x y : Term) := churchZeroTest ⬝ (y ⬝ x ⬝ predTerm)
def delta := lam (lam (test (var 1) (var 0) ⬝ test (var 0) (var 1) ⬝ F))

theorem diff (m n : Nat) : Conv (church n ⬝ church m ⬝ predTerm) (church (m-n)) := by
  apply (church_headRed _ _ _).conv.trans
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [Nat.sub_succ]
    exact (arg predTerm ih).trans (pred_run _)

theorem le_test (m n : Nat) : Conv (test (church m) (church n)) (if m ≤ n then T else F) := by
  apply (arg churchZeroTest (diff m n)).trans
  split
  · rename_i h; rw [Nat.sub_eq_zero_of_le h]; exact church_zeroTest.2.1
  · rename_i h
    obtain ⟨j, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)))
    rw [e]; exact church_zeroTest.2.2 j

theorem pred_closed : predTerm.Closed := by
  simp [predTerm, z, s, i, Closed, Fresh, churchSucc, church, iter]

theorem delta_run (m n : Nat) : Conv (delta ⬝ church m ⬝ church n) (if m = n then T else F) := by
  apply Conv.trans (Beta.appL _ (.root _ _)).conv
  apply Conv.trans (Beta.root _ _).conv
  simp only [test, inst, Term.subst, up, single, (church_closed m).rename, (church_closed m).subst,
    church_zeroTest.1.subst, pred_closed.subst, F]
  change Conv (test (church m) (church n) ⬝ test (church n) (church m) ⬝ F) _
  apply (fn (fn (le_test m n) _) _).trans
  apply (fn (arg _ (le_test n m)) _).trans
  repeat' split
  all_goals first | omega | exact (Beta.appL _ (.root _ _)).conv.trans (Beta.root _ _).conv

theorem delta_ok : IsDiscriminator family delta := by
  refine ⟨by simp [delta, test, churchZeroTest, predTerm, z, s, i, Closed, Fresh,
    churchSucc, church, iter, T, F], fun m n => ?_⟩
  have inj : Function.Injective swap := fun a b e =>
    (twice a).symm.trans ((congrArg swap e).trans (twice b))
  simpa only [family, inj.eq_iff] using delta_run (swap m) (swap n)

-- Also a different, explicitly non-minimal indexer. The bridge must work even
-- if it selects the second occurrence of zero. No appeal to FirstHit.
def late := lam (flipArgs ⬝ (churchSucc ⬝ var 0))

theorem late_closed : late.Closed := by simp [late, Closed, Fresh, churchSucc, flipArgs]

theorem late_run (n : Nat) : Conv (late ⬝ family n) (c (swap n + 1)) :=
  (Beta.root _ _).conv.trans ((arg flipArgs (church_successor.2 (swap n))).trans (flip_church _))

-- An open presentation of 1. Its only redex is inside the argument of f:
-- λx f. f ((λ_. x) y), where y is free variable 0.
def tricky := lam (lam (var 0 ⬝ (lam (var 2) ⬝ var 2)))

theorem trap : ¬ tricky.Closed ∧ ¬ tricky.Normal ∧ tricky.Fresh 1 ∧ Conv tricky (family 0) ∧
    ¬ HeadRed tricky (family 0) := by
  have b : Beta tricky (family 0) := .lam (.lam (.appR _ (.root _ _)))
  refine ⟨fun h => (h 0).2.2 rfl, fun h => h _ b, by simp [tricky, Fresh], b.conv, ?_⟩
  have stuck : ∀ v, ¬ HeadStep tricky v := by
    intro v e
    cases e with
    | spine a => cases a
    | lam a => cases a with
      | spine a => cases a
      | lam a => cases a with
        | spine a => cases a with | app _ a => cases a
  intro h
  have eq := (Relation.reflTransGen_iff_eq stuck).mp h
  contradiction

-- Negative control for one-sided enumeration: the same E covers all positive
-- numerals, but outputs zero too. This valid discriminator on the positives
-- identifies the extraneous zero with one. Runs.lean checks the consequence.
def pos (n : Nat) := church (n+1)
def posDelta := lam (lam (delta ⬝ (predTerm ⬝ var 1) ⬝ (predTerm ⬝ var 0)))

theorem junk : IsNormalFamily pos ∧ IsDiscriminator pos posDelta ∧ enumTerm.Closed ∧
    (∀ n, ∃ k, Conv (enumTerm ⬝ c k) (pos n)) ∧ ¬ IsEnumerator pos enumTerm := by
  refine ⟨⟨fun _ => church_normal _, fun _ => church_closed _,
    fun _ _ h => Nat.succ.inj (church_injective h)⟩, ⟨?_, ?_⟩, enum_ok.1,
    fun n => ⟨n+2, enum_run _⟩, ?_⟩
  · intro f
    simp [posDelta, Fresh, delta_ok.1 _, pred_closed _]
  · intro m n
    unfold pos
    apply Conv.trans (Beta.appL _ (.root _ _)).conv
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, Term.subst, up, single, (church_closed (m+1)).rename,
      (church_closed (m+1)).subst, delta_ok.1.subst, pred_closed.subst]
    exact (fn (arg delta (pred_run (m+1))) _).trans
      ((arg (delta ⬝ church m) (pred_run (n+1))).trans (delta_run m n))
  · intro h
    obtain ⟨n, hn⟩ := h.2.1 0
    exact Nat.succ_ne_zero n ((church_normalFamily.conv_iff (n+1) 0).mp (hn.symm.trans (enum_run 0)))

#print axioms junk
#print axioms normal
#print axioms enum_ok
#print axioms repeated
#print axioms delta_ok
#print axioms late_run
#print axioms trap
end Stress
