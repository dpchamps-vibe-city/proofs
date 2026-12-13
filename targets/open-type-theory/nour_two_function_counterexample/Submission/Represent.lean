import Submission.Pair

/-! Direct λ-programs for the converse. There is no appeal to an all-functions
representation theorem or to an evaluator for the numeral system. -/
namespace Nour
open Tronci Tronci.Term

variable {d : ℕ → Term} {a b : ℕ → ℕ}

private theorem left {x y : Term} (e : Conv x y) (t : Term) : Conv (x ⬝ t) (y ⬝ t) :=
  e.map (· ⬝ t) (Beta.appL t)

private theorem right (t : Term) {x y : Term} (e : Conv x y) : Conv (t ⬝ x) (t ⬝ y) :=
  e.map (app t) (Beta.appR t)

private theorem yes {p : Term} (h : Conv p T) (x y : Term) : Conv (p ⬝ x ⬝ y) x := by
  refine (left (left h x) y).trans ((left (Beta.root _ _).conv y).trans ?_)
  have e := (Beta.root (x.rename Nat.succ) y).conv
  rw [inst_shift] at e; exact e

private theorem no {p : Term} (h : Conv p F) (x y : Term) : Conv (p ⬝ x ⬝ y) y :=
  (left (left h x) y).trans ((left (Beta.root _ _).conv y).trans (Beta.root _ _).conv)

/-- `λx.A (B x)` -/
private theorem compose {A B : Term} (cA : A.Closed) (cB : B.Closed) :
    ∃ C : Term, C.Closed ∧ ∀ x, Conv (C ⬝ x) (A ⬝ (B ⬝ x)) := by
  refine ⟨lam (A ⬝ (B ⬝ var 0)), fun i => ⟨cA _, cB _, Nat.zero_ne_add_one _⟩, fun x => ?_⟩
  simpa only [inst, subst, cA.subst, cB.subst, single] using (Beta.root (A ⬝ (B ⬝ var 0)) x).conv

theorem Rep.comp (ha : Rep d a) (hb : Rep d b) : Rep d (a ∘ b) := by
  obtain ⟨A, cA, e⟩ := ha
  obtain ⟨B, cB, h⟩ := hb
  obtain ⟨C, cC, run⟩ := compose cA cB
  exact ⟨C, cC, fun n => (run _).trans ((right A (h n)).trans (e _))⟩

theorem boolean_of_numeric (hz : Rep d numericZero) {B : Term} (cB : B.Closed)
    (b₀ : Conv (B ⬝ d 0) T) (b₁ : Conv (B ⬝ d 1) F) : ∃ Z, IsZeroTest d Z := by
  obtain ⟨D, cD, e⟩ := hz
  obtain ⟨Z, cZ, run⟩ := compose cB cD
  exact ⟨Z, cZ, (run _).trans ((right B (e 0)).trans b₀),
    fun n => (run _).trans ((right B (e (n+1))).trans b₁)⟩

private theorem guarded (hd : IsNumeralSystem d) {Z A : Term} (hz : IsZeroTest d Z)
    (cA : A.Closed) (h : ∀ n, Conv (A ⬝ d (n+1)) (d (a (n+1)))) : Rep d a := by
  let body := Z ⬝ var 0 ⬝ d (a 0) ⬝ (A ⬝ var 0)
  have run (x : Term) : Conv (lam body ⬝ x) (Z ⬝ x ⬝ d (a 0) ⬝ (A ⬝ x)) := by
    simpa only [body, inst, subst, hz.1.subst, (hd.closed _).subst, cA.subst, single] using
      (Beta.root body x).conv
  refine ⟨lam body, fun i => ⟨⟨⟨hz.1 _, Nat.zero_ne_add_one _⟩, hd.closed _ _⟩,
    cA _, Nat.zero_ne_add_one _⟩, ?_⟩
  rintro (_ | n)
  · exact (run _).trans (yes hz.2.1 _ _)
  · exact (run _).trans ((no (hz.2.2 n) _ _).trans (h n))

private theorem numeric_of_boolean (hd : IsNumeralSystem d) {Z : Term} (hz : IsZeroTest d Z) :
    Rep d numericZero := by
  refine guarded hd hz (A := lam (d 1)) (fun _ => hd.closed _ _) (fun n => ?_)
  have e := (Beta.root (d 1) (d (n+1))).conv
  rw [inst, (hd.closed 1).subst] at e; exact e

/-! Self-application supplies recursion. The two β lemmas below just fill
consecutive de Bruijn slots, including for open arguments. -/

private def push (x : Term) (σ : ℕ → Term) : ℕ → Term
  | 0 => x
  | i+1 => σ i

private theorem enter (t : Term) (σ : ℕ → Term) (x : Term) :
    (t.subst (up σ)).inst x = t.subst (push x σ) := by
  rw [inst, subst_subst]
  congr 1
  funext i; cases i with
  | zero => rfl
  | succ i => exact inst_shift (σ i) _

private theorem beta₂ (t x y : Term) :
    Conv (lam (lam t) ⬝ x ⬝ y) (t.subst (push y (single x))) := by
  rw [← enter]
  exact (left (Beta.root _ _).conv y).trans (Beta.root _ _).conv

private theorem beta₃ (t x y z : Term) :
    Conv (lam (lam (lam t)) ⬝ x ⬝ y ⬝ z) (t.subst (push z (push y (single x)))) := by
  rw [← enter]
  exact (left (beta₂ (lam t) x y) z).trans (Beta.root _ _).conv

/-- `D x = Z x d₀ (S (S (D (P x))))`. The predecessor branch is discarded at zero. -/
private theorem double (hd : IsNumeralSystem d) {S P Z : Term} (hs : IsSuccessor d S)
    (hp : IsPredecessor d P) (hz : IsZeroTest d Z) : Rep d f := by
  let body := Z ⬝ var 0 ⬝ d 0 ⬝ (S ⬝ (S ⬝ (var 1 ⬝ var 1 ⬝ (P ⬝ var 0))))
  let L := lam (lam body)
  have cL : L.Closed := by
    intro i
    simp [L, body, Fresh, show ∀ j, S.Fresh j from hs.1, show ∀ j, P.Fresh j from hp.1,
      show ∀ j, Z.Fresh j from hz.1, show ∀ j, (d 0).Fresh j from hd.closed 0]
  let D := L ⬝ L
  have run (x : Term) : Conv (D ⬝ x) (Z ⬝ x ⬝ d 0 ⬝ (S ⬝ (S ⬝ (D ⬝ (P ⬝ x))))) := by
    simpa only [body, subst, push, single, hs.1.subst, hp.1.subst, hz.1.subst,
      (hd.closed 0).subst] using beta₂ body L x
  refine ⟨D, fun i => ⟨cL i, cL i⟩, fun n => ?_⟩
  induction n with
  | zero => exact (run _).trans (yes hz.2.1 _ _)
  | succ n ih =>
    refine (run _).trans ((no (hz.2.2 n) _ _).trans ?_)
    have e := (right D (hp.2 n)).trans ih
    rw [show f (n+1) = f n + 1 + 1 by unfold f; omega]
    exact (right S ((right S e).trans (hs.2 _))).trans (hs.2 _)

/-- Compute `weave a b (2*m+n)` on inputs `d n, d m`. At n = 0 or 1
return `A m` or `B m`; otherwise subtract two and increase m. The first
predecessor is guarded by `Z x`, the second by `Z (P x)`. -/
private theorem interleave (hd : IsNumeralSystem d) {S P Z : Term} (hs : IsSuccessor d S)
    (hp : IsPredecessor d P) (hz : IsZeroTest d Z) (ha : Rep d a) (hb : Rep d b) :
    Rep d (weave a b) := by
  obtain ⟨A, cA, hA⟩ := ha
  obtain ⟨B, cB, hB⟩ := hb
  let body := Z ⬝ var 1 ⬝ (A ⬝ var 0) ⬝
    (Z ⬝ (P ⬝ var 1) ⬝ (B ⬝ var 0) ⬝
      (var 2 ⬝ var 2 ⬝ (P ⬝ (P ⬝ var 1)) ⬝ (S ⬝ var 0)))
  let L := lam (lam (lam body))
  have cL : L.Closed := by
    intro i
    simp [L, body, Fresh, show ∀ j, S.Fresh j from hs.1, show ∀ j, P.Fresh j from hp.1,
      show ∀ j, Z.Fresh j from hz.1, show ∀ j, A.Fresh j from cA, show ∀ j, B.Fresh j from cB]
  let R := L ⬝ L
  have run (x y : Term) : Conv (R ⬝ x ⬝ y)
      (Z ⬝ x ⬝ (A ⬝ y) ⬝ (Z ⬝ (P ⬝ x) ⬝ (B ⬝ y) ⬝ (R ⬝ (P ⬝ (P ⬝ x)) ⬝ (S ⬝ y)))) := by
    simpa only [body, subst, push, single, hs.1.subst, hp.1.subst, hz.1.subst,
      cA.subst, cB.subst] using beta₃ body L x y
  have loop (n m : ℕ) : Conv (R ⬝ d n ⬝ d m) (d (weave a b (2*m+n))) := by
    induction n using Nat.twoStepInduction generalizing m with
    | zero =>
      rw [Nat.add_zero, weave_even]
      exact (run _ _).trans ((yes hz.2.1 _ _).trans (hA m))
    | one =>
      rw [weave_odd]
      have e := (right Z (hp.2 0)).trans hz.2.1
      exact (run _ _).trans ((no (hz.2.2 0) _ _).trans ((yes e _ _).trans (hB m)))
    | more n ih _ =>
      have e := (right Z (hp.2 (n+1))).trans (hz.2.2 n)
      refine (run _ _).trans ((no (hz.2.2 (n+1)) _ _).trans ((no e _ _).trans ?_))
      have pp := (right P (hp.2 (n+1))).trans (hp.2 n)
      rw [show 2*m+(n+2) = 2*(m+1)+n by omega]
      exact (left (right R pp) _).trans ((right _ (hs.2 m)).trans (ih (m+1)))
  have cR : R.Closed := fun i => ⟨cL i, cL i⟩
  refine ⟨lam (R ⬝ var 0 ⬝ d 0), fun _ => ⟨⟨cR _, Nat.zero_ne_add_one _⟩, hd.closed _ _⟩,
    fun n => ?_⟩
  have e := (Beta.root (R ⬝ var 0 ⬝ d 0) (d n)).conv
  rw [inst, subst, subst, cR.subst, (hd.closed 0).subst, subst, single] at e
  exact e.trans (by simpa using loop n 0)

/-- The only non-compositional programs needed for g besides doubling are
parity splitting, numeric zero test and the *guarded* truncated predecessor. -/
theorem represent_pair (hd : IsNumeralSystem d) (h : Adequate d) : Rep d f ∧ Rep d g := by
  obtain ⟨⟨S, hs⟩, ⟨P, hp⟩, ⟨Z, hz⟩⟩ := h
  have hf := double hd hs hp hz
  have succ : Rep d Nat.succ := ⟨S, hs⟩
  have pred : Rep d (fun n => n-1) := guarded hd hz hp.1 hp.2
  have inner := interleave hd hs hp hz (succ.comp hf) (numeric_of_boolean hd hz)
  exact ⟨hf, interleave hd hs hp hz (interleave hd hs hp hz inner pred) succ⟩

end Nour
