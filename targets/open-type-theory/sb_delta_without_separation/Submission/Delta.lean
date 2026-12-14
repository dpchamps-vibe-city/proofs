import Support.StatmanBarendregt

/-!
# From a separator to a Church discriminator

Statman–Barendregt (2005), Theorem 20, (v) ⇒ (iii).  On a closed β-normal family `d`,
`Separable d` supplies one closed `D` and an injective label with
`D (d n) =β c (label n)` on the paper's step-first Church numerals.  We compose with a
closed equality test on Church numerals: it zero-tests the two truncated differences.
The predecessor

    P = λn.λf.λz. n (λg.λh. h (g f)) (λu. z) (λu. u)

has `P (c (n+1)) =β c n` and `P (c 0) =β c 0`; iterating it once per step of the second
numeral (the truncated difference `a ⊖ b = iter P a b`) and applying the zero test
`cZ = λn. n (λ_.F) T` gives a boolean `a ≤ b`.  The conjunction of the two order tests is
the equality test, and

    Δ = λm.λn. eqNum (D m) (D n)

is closed and implements Def. 17(iii) on representatives through the injective label.
No enumerability of the V-set is needed in this direction.
-/

namespace SBDelta

open Tronci Tronci.Term StatmanBarendregt

/-- One step of the countdown pair: `λg.λh. h (g f)`, where the abstracted `f` is the
function argument of the outer Church numeral and lives at index 3. -/
abbrev cG : Term := lam (lam (var 0 ⬝ (var 1 ⬝ var 3)))

/-- The seed of the countdown: `λu. z`, with the abstracted `z` at index 1. -/
abbrev cK : Term := lam (var 1)

/-- The projector: `λu. u`. -/
abbrev cI : Term := lam (var 0)

/-- Predecessor on the paper's numerals: `P = λn.λf.λz. n G K I`. -/
abbrev cPred : Term :=
  lam (lam (lam ((var 2) ⬝ cG ⬝ cK ⬝ cI)))

/-- Zero test on the paper's numerals: `cZ = λn. n (λ_.F) T`. -/
abbrev cZ : Term := lam (var 0 ⬝ (lam F) ⬝ T)

/-- `λa.λb. A B A` with `A = cZ (b P a)` and `B = cZ (a P b)`.  The Church boolean
`A B A` is `A ∧ B`: on `T` it selects `B`, on `F` it answers `F`. -/
abbrev eqNum : Term :=
  lam (lam (((cZ ⬝ (var 0 ⬝ cPred ⬝ var 1)) ⬝ (cZ ⬝ (var 1 ⬝ cPred ⬝ var 0))) ⬝
    (cZ ⬝ (var 0 ⬝ cPred ⬝ var 1))))

theorem eqNum_closed : eqNum.Closed := by
  intro i
  change (((cZ ⬝ (var 0 ⬝ cPred ⬝ var 1)) ⬝ (cZ ⬝ (var 1 ⬝ cPred ⬝ var 0))) ⬝
    (cZ ⬝ (var 0 ⬝ cPred ⬝ var 1))).Fresh (i + 2)
  simp [Fresh, T, F]

/-- `(G t) I =β t f`: handing the projector `I` to a countdown pair resumes the countdown
with the abstracted function `f = var 1`. -/
theorem descendI (t : Term) : Conv ((cG ⬝ t) ⬝ cI) (t ⬝ (var 1)) := by
  have h1 := (Beta.root (lam (var 0 ⬝ (var 1 ⬝ var 3))) t).conv
  have h1' : Conv (cG ⬝ t) (lam ((var 0) ⬝ ((t.rename Nat.succ) ⬝ (var 2)))) := by
    simpa [Term.inst, Term.subst, Term.up, Term.single, Term.rename] using h1
  have h2 := (Beta.root ((var 0) ⬝ ((t.rename Nat.succ) ⬝ (var 2))) cI).conv
  have h2' : Conv ((lam ((var 0) ⬝ ((t.rename Nat.succ) ⬝ (var 2)))) ⬝ cI)
      (cI ⬝ (t ⬝ (var 1))) := by
    simpa [Term.inst, Term.subst, Term.up, Term.single, Term.rename,
      Term.subst_rename, Term.subst_id] using h2
  have h3 := (Beta.root (var 0) (t ⬝ (var 1))).conv
  have h3' : Conv (cI ⬝ (t ⬝ (var 1))) (t ⬝ (var 1)) := by
    simpa [Term.inst, Term.subst, Term.single] using h3
  exact (h1'.map (fun u => u ⬝ cI) (fun e => Beta.appL cI e)).trans (h2'.trans h3')

/-- `(G t) f =β f (t f)`: driving the countdown pair with the function argument itself. -/
theorem descendF (t : Term) : Conv ((cG ⬝ t) ⬝ (var 1)) ((var 1) ⬝ (t ⬝ (var 1))) := by
  have h1 := (Beta.root (lam (var 0 ⬝ (var 1 ⬝ var 3))) t).conv
  have h1' : Conv (cG ⬝ t) (lam ((var 0) ⬝ ((t.rename Nat.succ) ⬝ (var 2)))) := by
    simpa [Term.inst, Term.subst, Term.up, Term.single, Term.rename] using h1
  have h2 := (Beta.root ((var 0) ⬝ ((t.rename Nat.succ) ⬝ (var 2))) (var 1)).conv
  have h2' : Conv ((lam ((var 0) ⬝ ((t.rename Nat.succ) ⬝ (var 2)))) ⬝ (var 1))
      ((var 1) ⬝ (t ⬝ (var 1))) := by
    simpa [Term.inst, Term.subst, Term.up, Term.single, Term.rename,
      Term.subst_rename, Term.subst_id] using h2
  exact (h1'.map (fun u => u ⬝ (var 1)) (fun e => Beta.appL (var 1) e)).trans h2'

/-- `iter G K n f =β f^n z` under the abstraction `λf.λz`; the iterate counts up with
the function. -/
theorem applyVar (k : Nat) : Conv (iter cG cK k ⬝ (var 1)) (iter (var 1) (var 0) k) := by
  cases k with
  | zero =>
    change Conv (cK ⬝ (var 1)) (var 0)
    simpa [Term.inst, Term.subst, Term.single] using (Beta.root (var 1) (var 1)).conv
  | succ k =>
    change Conv ((cG ⬝ iter cG cK k) ⬝ (var 1)) (iter (var 1) (var 0) (Nat.succ k))
    have hd := descendF (iter cG cK k)
    have ih := applyVar k
    exact hd.trans (ih.map (fun u => (var 1) ⬝ u) (fun e => Beta.appR (var 1) e))

/-- Projecting the countdown with `I` yields the predecessor numeral: on the abstracted
`f = var 1` and `z = var 0` the answer is `f^{n-1} z`. -/
theorem combo (k : Nat) : Conv (iter cG cK k ⬝ cI) (iter (var 1) (var 0) (Nat.pred k)) := by
  cases k with
  | zero =>
    change Conv (cK ⬝ cI) (var 0)
    simpa [Term.inst, Term.subst, Term.single] using (Beta.root (var 1) cI).conv
  | succ k =>
    change Conv ((cG ⬝ iter cG cK k) ⬝ cI) (iter (var 1) (var 0) (Nat.pred (Nat.succ k)))
    rw [Nat.pred_succ]
    exact (descendI (iter cG cK k)).trans (applyVar k)

/-- On a successor numeral the countdown returns the `n`-th numeral, i.e.
`P (c (n+1)) =β c n`; at zero it returns `c 0`.  Both are covered by the truncated
`Nat.pred`. -/
theorem cPred_conv (n : Nat) : Conv (cPred ⬝ c n) (c (Nat.pred n)) := by
  have h := (Beta.root (lam (lam ((var 2) ⬝ cG ⬝ cK ⬝ cI))) (c n)).conv
  have h' : Conv (cPred ⬝ c n) (lam (lam ((c n) ⬝ cG ⬝ cK ⬝ cI))) := by
    simpa [Term.inst, Term.subst, Term.up, Term.single, (c_closed n).rename, Term.rename]
      using h
  have tail1 : Conv (lam (lam ((c n) ⬝ cG ⬝ cK ⬝ cI)))
      (lam (lam (iter cG cK n ⬝ cI))) := by
    exact (c_iter n cG cK).map
      (fun t => lam (lam (t ⬝ cI))) (fun e => .lam (.lam (e.appL cI)))
  have tail2 : Conv (lam (lam (iter cG cK n ⬝ cI))) (c (Nat.pred n)) := by
    exact (combo n).map (fun t => lam (lam t)) (fun e => .lam (.lam e))
  exact h'.trans (tail1.trans tail2)

/-- The algebra of the truncated difference: iterating `P` `b` times over `c a` gives
the truncated subtraction `c (a - b)`. -/
theorem monus (a b : Nat) : Conv (iter cPred (c a) b) (c (a - b)) := by
  induction b with
  | zero =>
    simpa [iter] using (Conv.refl (c a))
  | succ b ih =>
    change Conv (cPred ⬝ iter cPred (c a) b) (c (a - (b + 1)))
    have step1 : Conv (cPred ⬝ iter cPred (c a) b) (cPred ⬝ c (a - b)) :=
      ih.map (fun t => cPred ⬝ t) (fun e => Beta.appR cPred e)
    have step2 : Conv (cPred ⬝ c (a - b)) (c (Nat.pred (a - b))) := cPred_conv (a - b)
    have step3 : Conv (c (Nat.pred (a - b))) (c (a - (b + 1))) := by
      rw [Nat.pred_eq_sub_one, Nat.sub_sub]
      exact Conv.refl _
    exact step1.trans (step2.trans step3)

/-- `iter (λ_.F) T n` answers `T` at `n = 0` and `F` otherwise. -/
theorem iter_lamF_T (n : Nat) : Conv (iter (lam F) T n) (if n = 0 then T else F) := by
  cases n with
  | zero =>
    simpa [iter] using (Conv.refl T)
  | succ k =>
    have hk : ¬ (k + 1 = 0) := Nat.succ_ne_zero k
    rw [ite_eq_right hk]
    change Conv ((lam F) ⬝ iter (lam F) T k) F
    have h := (Beta.root F (iter (lam F) T k)).conv
    exact h

/-- The zero test on the paper's numerals. -/
theorem cZ_conv (n : Nat) : Conv (cZ ⬝ c n) (if n = 0 then T else F) := by
  have h := (Beta.root (var 0 ⬝ (lam F) ⬝ T) (c n)).conv
  have h' : Conv (cZ ⬝ c n) ((c n) ⬝ (lam F) ⬝ T) := by
    simpa [cZ, Term.inst, Term.subst, Term.up, Term.single, Term.rename, T, F] using h
  exact h'.trans ((c_iter n (lam F) T).trans (iter_lamF_T n))

/-- A Church boolean applied to a pair of branches picks the first. -/
theorem boolTrue (u v : Term) : Conv ((T ⬝ u) ⬝ v) u := by
  have s1 : Beta (((T ⬝ u) ⬝ v)) ((lam (u.rename Nat.succ)) ⬝ v) := by
    have inner : Beta (T ⬝ u) (lam (u.rename Nat.succ)) := by
      simpa only [T, Term.inst, Term.subst, Term.up, Term.single] using
        (Beta.root (lam (var 1)) u)
    exact inner.appL v
  have s2 : Beta ((lam (u.rename Nat.succ)) ⬝ v) u := by
    simpa only [Term.inst_shift] using (Beta.root (u.rename Nat.succ) v)
  exact s1.conv.trans s2.conv

/-- A Church boolean applied to a pair of branches picks the second. -/
theorem boolFalse (u v : Term) : Conv ((F ⬝ u) ⬝ v) v := by
  have s1 : Beta (((F ⬝ u) ⬝ v)) ((lam (var 0)) ⬝ v) := by
    have inner : Beta (F ⬝ u) (lam (var 0)) := by
      simpa only [F, Term.inst, Term.subst, Term.up, Term.single] using
        (Beta.root (lam (var 0)) u)
    exact inner.appL v
  have s2 : Beta ((lam (var 0)) ⬝ v) v := by
    simpa only [Term.inst, Term.subst, Term.single] using (Beta.root (var 0) v)
  exact s1.conv.trans s2.conv

/-- The order test on Church numerals: `cZ (b P a) =β` `T` iff `a ≤ b`. -/
theorem leNum_conv (a b : Nat) :
    Conv (cZ ⬝ (c b ⬝ cPred ⬝ (c a))) (if a ≤ b then T else F) := by
  have hc1 : Conv (c b ⬝ cPred ⬝ (c a)) (iter cPred (c a) b) := c_iter b cPred (c a)
  have hc2 : Conv (iter cPred (c a) b) (c (a - b)) := monus a b
  have chain : Conv (cZ ⬝ (c b ⬝ cPred ⬝ (c a))) (cZ ⬝ (c (a - b))) :=
    (hc1.map (fun u => cZ ⬝ u) (fun e => Beta.appR cZ e)).trans
      (hc2.map (fun u => cZ ⬝ u) (fun e => Beta.appR cZ e))
  have hz := cZ_conv (a - b)
  by_cases hle : a ≤ b
  · have hz0 : a - b = 0 := Nat.sub_eq_zero_of_le hle
    have hzT : Conv (cZ ⬝ (c (a - b))) T := by simpa [hz0] using hz
    rw [ite_eq_left hle]
    exact chain.trans hzT
  · have hz0 : a - b ≠ 0 := fun h0 => hle ((Nat.sub_eq_zero_iff_le).mp h0)
    have hzF : Conv (cZ ⬝ (c (a - b))) F := by simpa [hz0] using hz
    rw [ite_eq_right hle]
    exact chain.trans hzF

/-- The equality test on Church numerals: `eqNum (c a) (c b) =β` `T` iff `a = b`. -/
theorem eqNum_conv (a b : Nat) : Conv (eqNum ⬝ c a ⬝ c b) (if a = b then T else F) := by
  let A'' : Term := cZ ⬝ (c b ⬝ cPred ⬝ (c a))
  let B'' : Term := cZ ⬝ ((c a) ⬝ cPred ⬝ (c b))
  let X' : Term := ((cZ ⬝ (var 0 ⬝ cPred ⬝ (c a))) ⬝ (cZ ⬝ ((c a) ⬝ cPred ⬝ (var 0)))) ⬝
    (cZ ⬝ (var 0 ⬝ cPred ⬝ (c a)))
  have e1body := (Beta.root
      (lam (((cZ ⬝ (var 0 ⬝ cPred ⬝ var 1)) ⬝ (cZ ⬝ (var 1 ⬝ cPred ⬝ var 0))) ⬝
             (cZ ⬝ (var 0 ⬝ cPred ⬝ var 1))))
      (c a)).conv
  have e1 : Conv (eqNum ⬝ c a)
      (lam (((cZ ⬝ (var 0 ⬝ cPred ⬝ (c a))) ⬝ (cZ ⬝ ((c a) ⬝ cPred ⬝ (var 0)))) ⬝
        (cZ ⬝ (var 0 ⬝ cPred ⬝ (c a))))) := by
    simpa [eqNum, cZ, cPred, cG, cK, cI, Term.inst, Term.subst, Term.up, Term.single,
      (c_closed a).rename, Term.rename, T, F] using e1body
  have rb := (Beta.root X' (c b)).conv
  have e2 : Conv (eqNum ⬝ c a ⬝ c b) (X'.inst (c b)) :=
    (e1.map (fun u => u ⬝ (c b)) (fun e => Beta.appL (c b) e)).trans rb
  have e2' : Conv (eqNum ⬝ c a ⬝ c b) ((A'' ⬝ B'') ⬝ A'') := by
    simpa [X', A'', B'', cPred, cZ, T, F, Term.inst, Term.subst, Term.up, Term.single,
      Term.rename, (c_closed a).subst] using e2
  have Am : Conv A'' (if a ≤ b then T else F) := by
    simpa using (leNum_conv a b)
  have Bm : Conv B'' (if b ≤ a then T else F) := by
    have hc1 : Conv ((c a) ⬝ cPred ⬝ (c b)) (iter cPred (c b) a) := c_iter a cPred (c b)
    have hc2 : Conv (iter cPred (c b) a) (c (b - a)) := monus b a
    have chain : Conv (cZ ⬝ ((c a) ⬝ cPred ⬝ (c b))) (cZ ⬝ (c (b - a))) :=
      (hc1.map (fun u => cZ ⬝ u) (fun e => Beta.appR cZ e)).trans
        (hc2.map (fun u => cZ ⬝ u) (fun e => Beta.appR cZ e))
    have hz := cZ_conv (b - a)
    have hb : Conv (cZ ⬝ ((c a) ⬝ cPred ⬝ (c b))) (if b ≤ a then T else F) := by
      by_cases hle : b ≤ a
      · have hz0 : b - a = 0 := Nat.sub_eq_zero_of_le hle
        have hzT : Conv (cZ ⬝ (c (b - a))) T := by simpa [hz0] using hz
        rw [ite_eq_left hle]
        exact chain.trans hzT
      · have hz0 : b - a ≠ 0 := fun h0 => hle ((Nat.sub_eq_zero_iff_le).mp h0)
        have hzF : Conv (cZ ⬝ (c (b - a))) F := by simpa [hz0] using hz
        rw [ite_eq_right hle]
        exact chain.trans hzF
    simpa using hb
  by_cases he : a = b
  · rw [ite_eq_left he]
    have hle1 : a ≤ b := Nat.le_of_eq he
    have hle2 : b ≤ a := Nat.le_of_eq he.symm
    have AT : Conv A'' T := by
      rw [ite_eq_left hle1] at Am
      exact Am
    have BT : Conv B'' T := by
      rw [ite_eq_left hle2] at Bm
      exact Bm
    have s1 : Conv ((A'' ⬝ B'') ⬝ A'') ((T ⬝ B'') ⬝ A'') :=
      AT.map (fun u => (u ⬝ B'') ⬝ A'') (fun e => (e.appL B'').appL A'')
    have s2 : Conv ((T ⬝ B'') ⬝ A'') ((T ⬝ T) ⬝ A'') :=
      BT.map (fun u => (T ⬝ u) ⬝ A'') (fun e => (e.appR T).appL A'')
    have s3 : Conv ((T ⬝ T) ⬝ A'') T := boolTrue T A''
    exact e2'.trans (s1.trans (s2.trans s3))
  · rw [ite_eq_right he]
    have hab : a ≠ b := he
    rcases Nat.lt_or_gt_of_ne hab with hab | hba
    · have hle1 : a ≤ b := Nat.le_of_lt hab
      have hnot2 : ¬ b ≤ a := Nat.not_le_of_gt hab
      have AT : Conv A'' T := by
        rw [ite_eq_left hle1] at Am
        exact Am
      have BF : Conv B'' F := by
        rw [ite_eq_right hnot2] at Bm
        exact Bm
      have s1 : Conv ((A'' ⬝ B'') ⬝ A'') ((T ⬝ B'') ⬝ A'') :=
        AT.map (fun u => (u ⬝ B'') ⬝ A'') (fun e => (e.appL B'').appL A'')
      have s2 : Conv ((T ⬝ B'') ⬝ A'') ((T ⬝ F) ⬝ A'') :=
        BF.map (fun u => (T ⬝ u) ⬝ A'') (fun e => (e.appR T).appL A'')
      have s3 : Conv ((T ⬝ F) ⬝ A'') F := boolTrue F A''
      exact e2'.trans (s1.trans (s2.trans s3))
    · have hnot1 : ¬ a ≤ b := Nat.not_le_of_gt hba
      have AF : Conv A'' F := by
        rw [ite_eq_right hnot1] at Am
        exact Am
      have s1 : Conv ((A'' ⬝ B'') ⬝ A'') ((F ⬝ B'') ⬝ A'') :=
        AF.map (fun u => (u ⬝ B'') ⬝ A'') (fun e => (e.appL B'').appL A'')
      have s2 : Conv ((F ⬝ B'') ⬝ A'') A'' := boolFalse B'' A''
      exact e2'.trans (s1.trans (s2.trans AF))

end SBDelta
