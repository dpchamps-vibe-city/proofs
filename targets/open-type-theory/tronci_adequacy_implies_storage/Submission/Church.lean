import Submission.Standard

/-!
# Storing from a Church presentation

Generalize Nour's §3.1 example `λn f. n f J 0` to any closed successor `S` and
seed `z`. The **input** may be any presentation of a Church numeral; the
**output** is literally `Sⁿ z`. Adapted from the second review's nonvacuity
check, using the same `Standard.lean` as `tronci_storage_implies_adequacy`.
-/
namespace Tronci.Storage
open Term Queries

/-- Substitution for the body of `λx y. ...` after applying both arguments. -/
def args (x y : Term) : Nat → Term
  | 0 => y
  | 1 => x
  | i + 2 => var i

private theorem inst₂ (t x y : Term) :
    (t.subst (up (single x))).inst y = t.subst (args x y) := by
  rw [inst, subst_subst]
  congr 1
  funext i
  match i with
  | 0 => rfl
  | 1 => exact inst_shift x y
  | _ + 2 => rfl

theorem beta₂ (t x y : Term) : Steps (lam (lam t) ⬝ x ⬝ y) (t.subst (args x y)) := by
  rw [← inst₂]
  exact .head (.app y (.root _ _)) (.single (.root _ _))

/-- The source may have redexes before and between the two binders. Do not
normalize the body: its remaining standard reduction is used under `args`. -/
private theorem open₂ {t body : Term} (h : StdRed t (lam (lam body))) (x y : Term) :
    ∃ b, StdRed b body ∧ Steps (t ⬝ x ⬝ y) (b.subst (args x y)) := by
  cases h with
  | lam a h =>
    cases h with
    | @lam _ b _ k rest =>
      refine ⟨b, rest, ?_⟩
      have next := liftσ k (single x)
      rw [subst] at next
      rw [← inst₂]
      exact ((liftL (liftL a x) y).tail (.app y (.root _ _))).trans
        ((liftL next y).tail (.root _ _))

/-- `J k y = k (S y)` moves a successor onto the accumulator. -/
def J (S : Term) := lam (lam (var 1 ⬝ (S ⬝ var 0)))

/-- For closed `S` and `z`, read the Church input with `J S`, starting at `z`. -/
def store (S z : Term) := lam (lam (var 1 ⬝ var 0 ⬝ J S ⬝ z))

variable {S z : Term}

private theorem J_closed (hs : S.Closed) : (J S).Closed := by
  intro i
  simp [J, Fresh, hs _]

theorem store_closed (hs : S.Closed) (hz : z.Closed) : (store S z).Closed := by
  intro i
  simp [store, Fresh, J, hs _, hz _]

private theorem iter_succ (S y : Term) (n : Nat) : iter S (S ⬝ y) n = iter S y (n + 1) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (app S) ih

/-- When the remaining body standardizes to `gⁿ x`, setting `x := f` and
`g := J S` delivers `n` successors to the current argument `y`. -/
private theorem accumulate (hs : S.Closed) (f y : Term) (n : Nat) {t : Term}
    (h : StdRed t (iter (var 0) (var 1) n)) :
    Steps (t.subst (args f (J S)) ⬝ y) (f ⬝ iter S y n) := by
  induction n generalizing t y with
  | zero =>
    rw [iter] at h
    cases h with
    | var e => exact liftL (liftσ e (args f (J S))) y
  | succ n ih =>
    rw [iter] at h
    cases h with
    | app e l r =>
      cases l with
      | var k =>
        -- Expose the application and then its head, leaving the child untouched.
        have start := liftσ e (args f (J S))
        rw [subst] at start
        apply (liftL start y).trans
        apply (liftL (liftL (liftσ k (args f (J S))) _) y).trans
        have step (a : Term) : Steps (J S ⬝ a ⬝ y) (a ⬝ (S ⬝ y)) := by
          simpa only [J, subst, args, hs.subst] using beta₂ (var 1 ⬝ (S ⬝ var 0)) a y
        rw [← iter_succ]
        exact (step _).trans (ih _ r)

theorem store_run (hs : S.Closed) (hz : z.Closed) {n : Nat} {t : Term}
    (ht : Conv t (church n)) (f : Term) :
    HeadRed (store S z ⬝ t ⬝ f) (f ⬝ iter S z n) := by
  have start := beta₂ (var 1 ⬝ var 0 ⬝ J S ⬝ z) t f
  simp only [subst, args, (J_closed hs).subst, hz.subst] at start
  obtain ⟨_, hb, run⟩ := open₂ (StdRed.of_conv ht (church_normal n)) f (J S)
  exact toHead (start.trans ((liftL run z).trans (accumulate hs f z n hb)))

end Tronci.Storage

namespace Tronci

/-- Nour's Church operator works for every presentation, including open ones. -/
theorem church_storage : IsStorageOperator church (Storage.store churchSucc (church 0)) := by
  refine ⟨Storage.store_closed church_successor.1 (church_closed 0), fun n => ?_⟩
  obtain ⟨hc, he⟩ := church_successor.iter (church_closed 0) n
  exact ⟨_, hc, he, fun _ ht f _ => Storage.store_run church_successor.1 (church_closed 0) ht (.var f)⟩

theorem church_hasStorageOperator : HasStorageOperator church := ⟨_, church_storage⟩

theorem storage_nonvacuous : ∃ d, IsNumeralSystem d ∧ HasStorageOperator d :=
  ⟨church, church_numeralSystem, church_hasStorageOperator⟩

end Tronci
