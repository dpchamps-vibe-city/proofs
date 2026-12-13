import Submission.Church

/-!
# Nour (1997), §3.1, Theorem 8

Every adequate numeral system in the pure λ-calculus has a storage operator.
<https://arxiv.org/html/0905.0574#S3.SS1>

Factor the construction through Church numerals. Counting down with `P` and `Z`
needs only β-conversion. `Storage.store_run` then works on the resulting Church
presentation, producing Nour's exact (not necessarily normal) `τₙ = Sⁿ d₀`.
-/
namespace Tronci.Storage
open Term Queries

/-- `count = W W`, so `count x =β Z x 0̄ (churchSucc (count (P x)))`. -/
private def W (Z P : Term) := lam (lam (Z ⬝ var 0 ⬝ church 0 ⬝
  (churchSucc ⬝ (var 1 ⬝ var 1 ⬝ (P ⬝ var 0)))))

private def count (Z P : Term) := W Z P ⬝ W Z P

private theorem count_closed {Z P : Term} (hz : Z.Closed) (hp : P.Closed) :
    (count Z P).Closed := by
  have hw : (W Z P).Closed := by
    intro i
    simp [W, Fresh, hz _, hp _, church_closed 0 _, church_successor.1 _]
  exact fun i => ⟨hw i, hw i⟩

private theorem unfold_count {Z P : Term} (hz : Z.Closed) (hp : P.Closed) (x : Term) :
    Conv (count Z P ⬝ x) (Z ⬝ x ⬝ church 0 ⬝ (churchSucc ⬝ (count Z P ⬝ (P ⬝ x)))) := by
  have h := beta₂ (Z ⬝ var 0 ⬝ church 0 ⬝ (churchSucc ⬝ (var 1 ⬝ var 1 ⬝ (P ⬝ var 0))))
    (W Z P) x
  simp only [subst, args, hz.subst, hp.subst, (church_closed 0).subst, church_successor.1.subst] at h
  exact (toHead h).conv

private theorem branch {b : Term} {i : Nat} (h : Conv b (lam (lam (var i)))) (x y : Term) :
    Conv (b ⬝ x ⬝ y) (args x y i) :=
  (h.map (· ⬝ x ⬝ y) (fun e => .appL _ (.appL _ e))).trans (toHead (beta₂ (var i) x y)).conv

private theorem count_conv {d : Nat → Term} {Z P : Term} (hz : IsZeroTest d Z)
    (hp : IsPredecessor d P) (n : Nat) {θ : Term} (ht : Conv θ (d n)) :
    Conv (count Z P ⬝ θ) (church n) := by
  induction n generalizing θ with
  | zero =>
    apply (unfold_count hz.1 hp.1 θ).trans
    exact branch (i := 1) ((ht.map (app Z) (Beta.appR _)).trans hz.2.1) _ _
  | succ n ih =>
    apply (unfold_count hz.1 hp.1 θ).trans
    apply (branch (i := 0) ((ht.map (app Z) (Beta.appR _)).trans (hz.2.2 n)) _ _).trans
    have prev := (ht.map (app P) (Beta.appR _)).trans (hp.2 n)
    exact ((ih prev).map (app churchSucc) (Beta.appR _)).trans (church_successor.2 n)

/-- The storage operator for closed `S`, `Z`, `P` and `z = d₀`. -/
def fromPredecessor (S Z P z : Term) := lam (store S z ⬝ (count Z P ⬝ var 0))

/-- The counter appears only in the argument position where `store_run`
accepts an arbitrary presentation. -/
theorem of_predecessor {d : Nat → Term} {S Z P : Term} (h₀ : (d 0).Closed)
    (hs : IsSuccessor d S) (hz : IsZeroTest d Z) (hp : IsPredecessor d P) :
    IsStorageOperator d (fromPredecessor S Z P (d 0)) := by
  have co := store_closed hs.1 h₀
  have cc := count_closed hz.1 hp.1
  refine ⟨fun i => ⟨co _, cc _, Nat.zero_ne_add_one i⟩, fun n => ?_⟩
  obtain ⟨hc, he⟩ := hs.iter h₀ n
  refine ⟨_, hc, he, fun θ ht f _ => ?_⟩
  have start := (SpineStep.app (var f) (.root (store S (d 0) ⬝ (count Z P ⬝ var 0)) θ)).headRed
  simp only [inst, subst, co.subst, cc.subst, single] at start
  exact start.trans (store_run hs.1 h₀ (count_conv hz hp n ht) (var f))

end Tronci.Storage

open Tronci

theorem tronci_adequacy_implies_storage :
    ∀ d : Nat → Term, IsNumeralSystem d → IsAdequate d → HasStorageOperator d := by
  rintro d hd ⟨P, hp⟩
  obtain ⟨S, hs⟩ := hd.successor
  obtain ⟨Z, hz⟩ := hd.zeroTest
  exact ⟨_, Storage.of_predecessor (hd.closed 0) hs hz hp⟩
