import Submission.Ranked

/-!
# Moving between selected positions

`D (E k) = k` holds exactly at selected positions. One search loop serves both
successor and predecessor by moving the Church counter in opposite directions.
On a hit it returns `E k`, not the counter. All equations are β-conversions.
-/

namespace SBEnum
open Tronci Tronci.Term Tronci.Machine StatmanBarendregt SBDelta FirstHit

def body (E D step : Term) : Term :=
  lam (lam (eqNum ⬝ (D ⬝ (E ⬝ var 0)) ⬝ var 0 ⬝ (E ⬝ var 0) ⬝ (var 1 ⬝ (step ⬝ var 0))))

def scan (E D step : Term) : Term := θ ⬝ body E D step

/-- Move once *before* testing, or the scan would rediscover the current class. -/
def jump (E D step : Term) : Term := lam (scan E D step ⬝ (step ⬝ (D ⬝ var 0)))

variable {E D step : Term}

theorem scan_closed (he : E.Closed) (hd : D.Closed) (hs : step.Closed) :
    (scan E D step).Closed := by
  intro i
  refine ⟨θ_closed i, ?_⟩
  simp [body, Fresh, T, F, he _, hd _, hs _]

theorem jump_closed (he : E.Closed) (hd : D.Closed) (hs : step.Closed) :
    (jump E D step).Closed :=
  fun i => ⟨scan_closed he hd hs _, hs _, hd _, Nat.zero_ne_add_one i⟩

theorem unfold_scan (he : E.Closed) (hd : D.Closed) (hs : step.Closed) (x : Term) :
    Conv (scan E D step ⬝ x)
      (eqNum ⬝ (D ⬝ (E ⬝ x)) ⬝ x ⬝ (E ⬝ x) ⬝ (scan E D step ⬝ (step ⬝ x))) := by
  have hc := scan_closed he hd hs
  apply (l (θ_self (body E D step)) x).trans
  change Conv (body E D step ⬝ scan E D step ⬝ x) _
  apply Conv.trans (Beta.appL _ (.root _ _)).conv
  simp only [inst, subst, up, single, hd.subst, he.subst, hs.subst, hc.rename]
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, hd.subst, he.subst, hs.subst, hc.subst]
  exact .refl _

namespace Ranked
variable {e : Nat → Term} {f : Nat → Nat} (h : Ranked e f E D)
include h

theorem start (hs : step.Closed) (n : Nat) {k : Nat} (move : Conv (step ⬝ c (f n)) (c k)) :
    Conv (jump E D step ⬝ e n) (scan E D step ⬝ c k) := by
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, (scan_closed h.enumClosed h.indexClosed hs).subst,
    hs.subst, h.indexClosed.subst]
  exact r _ ((r step (h.encode n)).trans move)

/-- The program tests the position via the class `e j` at that position. -/
theorem test {k j : Nat} (at_k : Conv (E ⬝ c k) (e j)) :
    Conv (eqNum ⬝ (D ⬝ (E ⬝ c k)) ⬝ c k) (if f j = k then T else F) :=
  (l (r eqNum ((r D at_k).trans (h.encode j))) _).trans (eqNum_conv _ _)

theorem hit (hs : step.Closed) (n : Nat) :
    Conv (scan E D step ⬝ c (f n)) (e n) := by
  have t := h.test (h.decode n)
  rw [ite_eq_left rfl] at t
  apply (unfold_scan h.enumClosed h.indexClosed hs _).trans
  exact (l (l t _) _).trans ((yes _ _).trans (h.decode n))

/-- A position strictly between consecutive ranks is not selected, even if its
class is one of the endpoints. -/
theorem skip (hs : step.Closed) {n k i : Nat} (lo : f n < k) (hi : k < f (n + 1))
    (move : Conv (step ⬝ c k) (c i)) :
    Conv (scan E D step ⬝ c k) (scan E D step ⬝ c i) := by
  obtain ⟨j, hj⟩ := h.into k
  have ne : f j ≠ k := by
    rintro rfl
    exact Nat.not_succ_le_self n ((h.mono.lt_iff_lt.mp lo).trans_le
      (Nat.le_of_lt_succ (h.mono.lt_iff_lt.mp hi)))
  have t := h.test hj
  rw [ite_eq_right ne] at t
  apply (unfold_scan h.enumClosed h.indexClosed hs _).trans
  exact (l (l t _) _).trans ((no _ _).trans (r _ move))

theorem forward (n k : Nat) (lo : f n < k) (hi : k ≤ f (n + 1)) :
    Conv (scan E D cs ⬝ c k) (e (n + 1)) := by
  induction hi using Nat.decreasingInduction with
  | self => exact h.hit cs_closed _
  | of_succ k hk ih =>
    exact (h.skip cs_closed lo hk (cs_succ k)).trans (ih (Nat.lt_succ_of_lt lo))

theorem successor : IsSuccessor e (jump E D cs) := by
  refine ⟨jump_closed h.enumClosed h.indexClosed cs_closed, fun n => ?_⟩
  exact (h.start cs_closed n (cs_succ _)).trans
    (h.forward n _ (Nat.lt_succ_self _) (h.mono (Nat.lt_succ_self n)))

omit h in
theorem pred_closed : cPred.Closed := by simp [Closed, Fresh]

theorem backward (n k : Nat) (lo : f n ≤ k) (hi : k < f (n + 1)) :
    Conv (scan E D cPred ⬝ c k) (e n) := by
  induction k, lo using Nat.le_induction with
  | base => exact h.hit pred_closed _
  | succ k hk ih =>
    exact (h.skip pred_closed (Nat.lt_succ_of_le hk) hi (cPred_conv _)).trans
      (ih (Nat.lt_of_succ_lt hi))

theorem predecessor : IsPredecessor e (jump E D cPred) := by
  refine ⟨jump_closed h.enumClosed h.indexClosed pred_closed, fun n => ?_⟩
  have lt : f n < f (n + 1) := h.mono (Nat.lt_succ_self _)
  apply (h.start pred_closed (n + 1) (cPred_conv _)).trans
  exact h.backward n _ (Nat.le_pred_of_lt lt) (Nat.pred_lt_of_lt lt)

end Ranked
end SBEnum
