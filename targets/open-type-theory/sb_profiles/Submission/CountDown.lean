import Support.StatmanBarendregt

/-!
# The count-down counter of Theorem 20, equation (1)

Statman–Barendregt (2005), Theorem 20 proof, (i) ⇒ (ii): by Barendregt 1984, Lemma 6.4.5
there is an `H` with `H(vₙ) =β cₙ` for `vₙ = Sⁿ O`.  Mechanically: on an adequate system
`e` with predecessor `P` and zero test `Z`, the fixed-point counter

    H := Y (λh x. (Z x) (c 0) (cSuc (h (P x))))

satisfies `H (e k) =β c k` for every `k`: at zero the test returns `c 0`, and on a
successor iterate it passes back down and prepends one Church successor step.
-/

namespace SbCounter

open Tronci Tronci.Term StatmanBarendregt

/-- Successor on the paper's step-first Church numerals `c` (Def. 1(iv)): `c (k+1) =β S⁺ (c k)`. -/
def aSuc : Term := lam (lam (lam (var 1 ⬝ (var 2 ⬝ var 1 ⬝ var 0))))

theorem aSuc_closed : aSuc.Closed := by
  intro i
  simp [aSuc, Fresh]

theorem aSuc_conv (k : Nat) : Conv (aSuc ⬝ c k) (c (k + 1)) := by
  have h := (Beta.root (lam (lam (var 1 ⬝ (var 2 ⬝ var 1 ⬝ var 0)))) (c k)).conv
  simp only [aSuc, Term.inst, Term.subst, Term.up, Term.single, (c_closed k).rename] at h
  exact h.trans ((c_iter k (var 1) (var 0)).map
    (fun t => lam (lam (var 1 ⬝ t))) (fun e => .lam (.lam (Beta.appR (var 1) e))))

/-- The inner application part of the Curry fixed point, `λx. f (x x)`. -/
def yInner : Term := lam (var 1 ⬝ (var 0 ⬝ var 0))

/-- `Y = λf. (λx. f (x x)) (λx. f (x x))`. -/
def yComb : Term := lam (yInner ⬝ yInner)

theorem yComb_closed : yComb.Closed := by
  intro i
  simp [yComb, yInner, Fresh]

/-- `Y M =β M (Y M)` for every (possibly open) `M`.  Two β steps contract the
double redex; `inst_shift` cleans up the shifted recursive call's argument. -/
theorem yFixed (M : Term) : Conv (yComb ⬝ M) (M ⬝ (yComb ⬝ M)) := by
  let X : Term := yInner.inst M
  let B : Term := (M.rename Nat.succ) ⬝ (var 0 ⬝ var 0)
  have Xlam : X = lam B := rfl
  have b1 : Beta (yComb ⬝ M) (X ⬝ X) := by
    have hh : Beta (lam (yInner ⬝ yInner) ⬝ M) (X ⬝ X) := by
      simpa only [X, yInner, Term.inst, Term.subst] using (Beta.root (yInner ⬝ yInner) M)
    simpa only [yComb] using hh
  have e1 : B.inst X = M ⬝ (X ⬝ X) := by
    simp only [B, Term.inst, Term.subst, Term.single]
    rw [Term.subst_rename]
    congr 1
    exact Term.subst_id M
  have b2 : Beta (X ⬝ X) (M ⬝ (X ⬝ X)) := by
    have hh : Beta (X ⬝ X) (B.inst X) := by
      simpa only [Xlam] using (Beta.root B X)
    simpa only [e1] using hh
  have r1 : Conv (yComb ⬝ M) (X ⬝ X) := b1.conv
  exact r1.trans ((b2.conv).trans
    (r1.symm.map (fun t => M ⬝ t) (fun e => Beta.appR M e)))

/-- Counter core: `λh. λx. (Z x) (c 0) (cSuc (h (P x)))`. -/
def core (P Z : Term) : Term :=
  lam (lam (((Z ⬝ var 0) ⬝ (c 0)) ⬝ (aSuc ⬝ (var 1 ⬝ (P ⬝ var 0)))))

theorem core_closed {P Z : Term} (hP : P.Closed) (hZ : Z.Closed) : (core P Z).Closed := by
  intro i
  change (((Z ⬝ var 0) ⬝ (c 0)) ⬝ (aSuc ⬝ (var 1 ⬝ (P ⬝ var 0)))).Fresh (i + 2)
  simp only [Fresh, hZ (i + 2), hP (i + 2), aSuc_closed (i + 2), (c_closed 0) (i + 2)]
  simp

/-- The counter `H = Y (core P Z)`. -/
def counter (P Z : Term) : Term := yComb ⬝ core P Z

theorem counter_closed {P Z : Term} (hP : P.Closed) (hZ : Z.Closed) :
    (counter P Z).Closed := by
  intro i
  exact ⟨yComb_closed i, core_closed hP hZ i⟩

/-- The `λh.λx.…` body applied to a closed `H` unfolds in two β steps. -/
theorem run {P Z H : Term} (hP : P.Closed) (hZ : Z.Closed) (hH : H.Closed) (x : Term) :
    Conv ((core P Z ⬝ H) ⬝ x)
      (((Z ⬝ x) ⬝ (c 0)) ⬝ (aSuc ⬝ (H ⬝ (P ⬝ x)))) := by
  let B : Term := lam (((Z ⬝ var 0) ⬝ (c 0)) ⬝ (aSuc ⬝ (var 1 ⬝ (P ⬝ var 0))))
  let W : Term := ((Z ⬝ var 0) ⬝ (c 0)) ⬝ (aSuc ⬝ (H ⬝ (P ⬝ var 0)))
  have b1 : Beta ((core P Z ⬝ H) ⬝ x) ((B.inst H) ⬝ x) :=
    (Beta.root B H).appL x
  have bdef : B.inst H = lam W := by
    simp only [B, W, Term.inst, Term.subst, Term.up, Term.single,
      hZ.subst, hP.subst, aSuc_closed.subst, (c_closed 0).subst, hH.rename]
  have eqW : W.inst x = (((Z ⬝ x) ⬝ (c 0)) ⬝ (aSuc ⬝ (H ⬝ (P ⬝ x)))) := by
    simp only [W, Term.inst, Term.subst, Term.single,
      hZ.subst, hP.subst, aSuc_closed.subst, (c_closed 0).subst, hH.subst]
  have b2 : Beta ((B.inst H) ⬝ x) (((Z ⬝ x) ⬝ (c 0)) ⬝ (aSuc ⬝ (H ⬝ (P ⬝ x)))) := by
    have hh : Beta ((B.inst H) ⬝ x) (W.inst x) := by
      simpa only [bdef] using (Beta.root W x)
    simpa only [eqW] using hh
  exact b1.conv.trans b2.conv

/-- Applying a Church boolean `T` picks the first branch. -/
theorem ite_true (u v : Term) : Conv (((T ⬝ u) ⬝ v)) u := by
  have s1 : Beta (((T ⬝ u) ⬝ v)) ((lam (u.rename Nat.succ)) ⬝ v) := by
    have inner : Beta (T ⬝ u) (lam (u.rename Nat.succ)) := by
      simpa only [T, Term.inst, Term.subst, Term.up, Term.single] using
        (Beta.root (lam (var 1)) u)
    exact inner.appL v
  have s2 : Beta ((lam (u.rename Nat.succ)) ⬝ v) u := by
    simpa only [Term.inst_shift] using (Beta.root (u.rename Nat.succ) v)
  exact s1.conv.trans s2.conv

/-- Applying a Church boolean `F` picks the second branch. -/
theorem ite_false (u v : Term) : Conv (((F ⬝ u) ⬝ v)) v := by
  have s1 : Beta (((F ⬝ u) ⬝ v)) ((lam (var 0)) ⬝ v) := by
    have inner : Beta (F ⬝ u) (lam (var 0)) := by
      simpa only [F, Term.inst, Term.subst, Term.up, Term.single] using
        (Beta.root (lam (var 0)) u)
    exact inner.appL v
  have s2 : Beta ((lam (var 0)) ⬝ v) v := by
    simpa only [Term.inst, Term.subst, Term.single] using (Beta.root (var 0) v)
  exact s1.conv.trans s2.conv

/-- The zero test's boolean result acts as an if-then-else on the rest. -/
theorem underLeftApp {a b : Term} (h : Conv a b) (u v : Term) :
    Conv ((a ⬝ u) ⬝ v) ((b ⬝ u) ⬝ v) :=
  h.map (fun t => t ⬝ u ⬝ v) (fun e => e.appL u |>.appL v)

/-- Equation (1): on every iterate of an adequate system the counter returns the
matching Church numeral. -/
theorem counter_conv {e : Nat → Term} {P Z : Term} (hp : IsPredecessor e P)
    (hz : IsZeroTest e Z) (k : Nat) : Conv (counter P Z ⬝ e k) (c k) := by
  let H : Term := counter P Z
  have hH : H.Closed := by simpa [H] using counter_closed hp.1 hz.1
  have hfix : Conv H (core P Z ⬝ H) := yFixed (core P Z)
  have runH (x : Term) : Conv ((core P Z ⬝ H) ⬝ x)
      (((Z ⬝ x) ⬝ (c 0)) ⬝ (aSuc ⬝ (H ⬝ (P ⬝ x)))) := run hp.1 hz.1 hH x
  induction k with
  | zero =>
      have s1 : Conv (H ⬝ e 0) ((core P Z ⬝ H) ⬝ e 0) :=
        hfix.map (fun t => t ⬝ e 0) (fun b => Beta.appL (e 0) b)
      have s2 := runH (e 0)
      let X : Term := aSuc ⬝ (H ⬝ (P ⬝ e 0))
      have s3 : Conv (((Z ⬝ e 0) ⬝ (c 0)) ⬝ X) (((T ⬝ (c 0)) ⬝ X)) :=
        underLeftApp hz.2.1 (c 0) X
      have s4 : Conv (((T ⬝ (c 0)) ⬝ X)) (c 0) := ite_true (c 0) X
      simpa [H] using s1.trans (s2.trans (s3.trans s4))
  | succ k ih =>
      have s1 : Conv (H ⬝ e (k + 1)) ((core P Z ⬝ H) ⬝ e (k + 1)) :=
        hfix.map (fun t => t ⬝ e (k + 1)) (fun b => Beta.appL (e (k + 1)) b)
      have s2 := runH (e (k + 1))
      let Y : Term := aSuc ⬝ (H ⬝ (P ⬝ e (k + 1)))
      have s3 : Conv (((Z ⬝ e (k + 1)) ⬝ (c 0)) ⬝ Y) (((F ⬝ (c 0)) ⬝ Y)) :=
        underLeftApp (hz.2.2 k) (c 0) Y
      have s4 : Conv (((F ⬝ (c 0)) ⬝ Y)) Y := ite_false (c 0) Y
      have s5 : Conv Y (c (k + 1)) := by
        have p1 : Conv (H ⬝ (P ⬝ e (k + 1))) (H ⬝ e k) :=
          (hp.2 k).map (fun t => H ⬝ t) (fun b => Beta.appR H b)
        have p2 : Conv (aSuc ⬝ (H ⬝ (P ⬝ e (k + 1)))) (aSuc ⬝ (H ⬝ e k)) :=
          p1.map (fun t => aSuc ⬝ t) (fun b => Beta.appR aSuc b)
        have p3 : Conv (aSuc ⬝ (H ⬝ e k)) (aSuc ⬝ (c k)) :=
          ih.map (fun t => aSuc ⬝ t) (fun b => Beta.appR aSuc b)
        exact p2.trans (p3.trans (aSuc_conv k))
      simpa [H] using s1.trans (s2.trans (s3.trans (s4.trans s5)))

end SbCounter
