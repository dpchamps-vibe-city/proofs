import Submission.LockRun
import Submission.Delta

/-! # Transporting a numeral label through the two guards

Both guard theorems are conditional on successful observations. Compare
against the old label, then apply the boolean to two free variables.
-/
namespace SBInterlock
open Tronci Tronci.Term Tronci.Guards Tronci.Twice Tronci.Queries StatmanBarendregt

private def observe (t : Term) (k : Nat) : Term :=
  SBDelta.eqNum ⬝ t ⬝ c k ⬝ var 1 ⬝ var 2

private theorem answer {t x : Term} {j : Nat} (e : Conv (t.inst x) (c j)) (k : Nat) :
    Conv ((observe t k).inst x) (var (if j = k then 0 else 1)) := by
  have h := (Search.l (Search.r SBDelta.eqNum e) (c k)).trans (SBDelta.eqNum_conv j k)
  have run : (observe t k).inst x = SBDelta.eqNum ⬝ t.inst x ⬝ c k ⬝ var 0 ⬝ var 1 := by
    simp only [observe, inst, subst, (c_closed k).subst, single]; rfl
  rw [run]
  apply Conv.trans (Search.l (Search.l h _) _)
  split
  · exact Search.yes _ _
  · exact Search.no _ _

theorem blindQ (t : Term) (k : Nat) (h : Conv (t.inst I) (c k)) :
    ∃ N, ∀ n ≥ N, ∀ j, Conv (t.inst (Q n)) (c j) → j = k := by
  have a : Conv ((observe t k).inst I) (var 0) := by simpa using answer h k
  obtain ⟨N, hn⟩ := Guards.inseparable a
  refine ⟨N, fun n hnN j hj => ?_⟩
  have eq := hn n hnN _ (answer hj k)
  simpa using eq

theorem blindD (t : Term) (k : Nat) (h : Conv (t.inst I) (c k)) :
    ∃ N, ∀ n ≥ N, ∀ j, Conv (t.inst (Checkpoint.D n)) (c j) → j = k := by
  have a : Conv ((observe t k).inst I) (var 0) := by simpa using answer h k
  obtain ⟨N, hn⟩ := Checkpoint.limit (j := 0) (l := []) a
  refine ⟨N, fun n hnN j hj => ?_⟩
  apply Classical.byContradiction
  intro ne
  have b : Conv ((observe t k).inst (Checkpoint.D n)) (var 1) := by simpa [ne] using answer hj k
  obtain ⟨i,l,start,step⟩ := hn n hnN 1 [] b (Nat.zero_le _)
  have s := rigid_end (toHead start) (toHead (StdRed.to_var a)) (rigid 0 [])
  have u := rigid_end (toHead (step _ .refl)) (toHead (StdRed.to_var b)) (rigid 1 [])
  exact Nat.zero_ne_one ((apps_inj (m := []) (j := 0) s).1.symm.trans
    (apps_inj (m := []) (j := 1) u).1)

/-- If a bare-variable observation succeeds for every closed normal filling,
its open execution cannot demand the hole: the stack has some fixed finite
length and a closed normal filling can have more binders than that. -/
private theorem sameHead {w : Term}
    (total : ∀ y : Term, y.Closed → y.Normal → ∃ i : Nat, Conv (w.inst y) (var i))
    {a b : Term} {i j : Nat} (ha : Conv (w.inst a) (var i)) (hb : Conv (w.inst b) (var j)) :
    i = j := by
  obtain ⟨n, run⟩ := Run.of_steps (StdRed.to_var ha)
  obtain ⟨_,p,l,_,raw⟩ := Run.pull (x := w) (σ := single a) (l := []) (i := i) run
  have steps {k : Nat} {x y : Term} (h : Run k x y) : Steps x y := by
    induction h with
    | done => exact .refl
    | step e _ ih => exact .head e ih
  have fill (x : Term) : Steps (w.inst x) (apps (single x p) (l.map (Term.subst (single x)))) := by
    simpa only [inst,apps_subst,subst] using liftσ (steps raw) (single x)
  cases p with
  | zero =>
    let z := wait (l.length+1) I
    obtain ⟨v,hv⟩ := total z (wait_closed ic _) (wait_normal emitI.2.1 _)
    have tall : Tall (l.length+1) z := by simpa using (Tall.zero I).wait (l.length+1)
    have hit := (toHead (fill z)).conv.symm.trans hv
    exact (tall_excludes (l := []) (j := v) (tall.apps (l.map (Term.subst (single z))))
      (by simp) hit).elim
  | succ p =>
    have index {x : Term} {v : Nat} (hx : Conv (w.inst x) (var v)) : p = v := by
      have eq := rigid_end (j := p) (toHead (fill x)) (toHead (StdRed.to_var hx)) (rigid v [])
      exact (apps_inj (m := []) (j := v) eq).1
    exact (index ha).symm.trans (index hb)

theorem blindAll (t : Term) (total : ∀ u : Term, u.Closed → u.Normal → ∃ j, Conv (t.inst u) (c j))
    {a : Term} {k : Nat} (h : Conv (t.inst a) (c k)) (u : Term) (cu : u.Closed) (nu : u.Normal) :
    Conv (t.inst u) (c k) := by
  have every (y : Term) (cy : y.Closed) (ny : y.Normal) : ∃ i, Conv ((observe t k).inst y) (var i) := by
    obtain ⟨j,e⟩ := total y cy ny
    exact ⟨_,answer e k⟩
  obtain ⟨j,e⟩ := total u cu nu
  have eq : j = k := by simpa using sameHead every (answer e k) (answer h k)
  exact eq ▸ e

end SBInterlock
