import Submission.LockRun
import Submission.LockForm
import Submission.LockMiss
import Submission.Blind

/-!
# No colouring of the application graph

First compare two keys at a *common* lock. Once they have the same label,
change each lock separately, preserving that label. A last change to the
outer junk of each lock makes both crossed applications answer false.
-/
namespace SBInterlock
open Tronci Tronci.Term Tronci.Queries Tronci.Twice Tronci.Guards
open StatmanBarendregt SBHandshake

private theorem armedFits {p u : Term} {r m : Nat} (e : Emits p r) (le : r ≤ m)
    (cu : u.Closed) (nu : u.Normal) : Fits (armed r m u) p :=
  ⟨armed_closed _ _ cu, armed_normal _ _ nu, e.1, e.2.1,
    (armed_app _ _ _ _).trans (right_body e le _)⟩

private theorem under {a b : Term} (h : Conv a b) (P p : Term) :
    Conv (P ⬝ a ⬝ p) (P ⬝ b ⬝ p) := Search.l (Search.r _ h) _

/-- Applying D_m inside a larger context is allowed. We need labels only on
its normal reduct, not on arbitrary terms in the context. -/
theorem stable {P p : Term} (hp : Paints P) {r k : Nat} (e : Emits p r)
    (label : Conv (P ⬝ base ⬝ p) (c k)) :
    ∃ M, ∀ m ≥ M, ∀ u : Term, u.Closed → u.Normal → Conv (P ⬝ armed r m u ⬝ p) (c k) := by
  let t := P ⬝ via r (var 0) ⬝ p
  have plug (z : Term) : t.inst z = P ⬝ via r z ⬝ p := by
    simp only [t, inst, subst, hp.1.subst, via_sub, single, e.1.subst]
  have start : Conv (t.inst I) (c k) := by
    rw [plug]; exact (under (via_base r) _ _).trans label
  obtain ⟨N,hn⟩ := blindD t k start
  refine ⟨max N r, fun m hm u cu nu => ?_⟩
  have le := Nat.le_trans (Nat.le_max_right N r) hm
  let v := P ⬝ armed r m (var 0) ⬝ p
  have fill (a : Term) : v.inst a = P ⬝ armed r m a ⬝ p := by
    simp only [v, inst, subst, hp.1.subst, armed_sub, single, e.1.subst]
  have total (a : Term) (ca : a.Closed) (na : a.Normal) : ∃ j, Conv (v.inst a) (c j) := by
    rw [fill]; exact hp.2.1 _ _ (armedFits e le ca na)
  obtain ⟨j,out⟩ := total (Checkpoint.junk m) (wait_closed ic _) (junk_normal m)
  have eq : j = k := by
    apply hn m (Nat.le_trans (Nat.le_max_left N r) hm) j
    rw [plug]; rw [fill] at out
    exact (under (via_armed le) _ _).trans out
  rw [eq] at out
  rw [← fill]
  exact blindAll v total out u cu nu

private def stop (m s : Nat) := wait (m+s+3) F

private theorem stop_closed (m s : Nat) : (stop m s).Closed := wait_closed fc _
private theorem stop_normal (m s : Nat) : (stop m s).Normal := by
  apply wait_normal
  intro _ a; cases a with | lam a => cases a with | lam a => cases a

theorem impossible : ¬ ∃ P, Paints P := by
  rintro ⟨P,hp⟩
  obtain ⟨k,label⟩ := hp.2.1 _ _ (baseFits emitI)
  let t := P ⬝ base ⬝ var 0
  have plug (x : Term) : t.inst x = P ⬝ base ⬝ x := by
    simp only [t, inst, subst, hp.1.subst, (baseFits emitI).1.subst, single]
  obtain ⟨n,hn⟩ := blindQ t k (by rw [plug]; exact label)
  obtain ⟨j,out⟩ := hp.2.1 _ _ (baseFits (emitQ n))
  have eq := hn n (Nat.le_refl _) j (by rw [plug]; exact out)
  rw [eq] at out
  obtain ⟨a,ha⟩ := stable hp emitI label
  obtain ⟨b,hb⟩ := stable hp (emitQ n) out
  let m := a + b + (n+1)
  have small : n+1 ≤ m := by unfold m; omega
  have z := Nat.zero_le m
  have f := armedFits emitI z (stop_closed m (n+1)) (stop_normal m (n+1))
  have g := armedFits (emitQ n) small (stop_closed m 0) (stop_normal m 0)
  apply hp.2.2 _ _ _ _ f g
  · exact (armed_app _ _ _ _).trans (wrong_body (emitQ n) z small (Nat.succ_ne_zero _))
  · exact (armed_app _ _ _ _).trans (wrong_body emitI small z (Nat.zero_ne_add_one _))
  · exact (ha m (by unfold m; omega) _ (stop_closed _ _) (stop_normal _ _)).trans
      (hb m (by unfold m; omega) _ (stop_closed _ _) (stop_normal _ _)).symm

end SBInterlock
