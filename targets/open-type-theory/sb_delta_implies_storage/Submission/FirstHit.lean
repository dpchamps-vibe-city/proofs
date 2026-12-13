import Support.StatmanBarendregt
import Mathlib.Data.Nat.Find

/-!
# First-hit search with a Church discriminator and a λ-enumeration

Given a λ-enumerator `E` of the normal family `d` (Statman–Barendregt 2005, Lemma 11) and a
Church discriminator `Δ` (Def. 17(iii)), the closed term `D` below computes, on any input
`d n`, the Church numeral `c (label n)` where `label n` is the **first** enumeration index
`k` such that `E ⬝ c k` is β-convertible to `d n`. This is exactly the "first-hit" μ-search
of Theorem 20, (iv) ⇒ (v) (with `Φ(N) = Δ N` from (iii) ⇒ (iv)), implemented with a
fixed-point combinator; repeated entries of the enumeration cause no difficulty.

The matching enumeration witness is kept in the conclusion: `E ⬝ c (label n)` is convertible
to `d n`. This also lets a storage operator reconstruct a closed representative from the label.
-/

namespace FirstHit

open Tronci Tronci.Term StatmanBarendregt

set_option linter.unusedSimpArgs false

private theorem under (f : Term) {u v : Term} (h : Conv u v) : Conv (f ⬝ u) (f ⬝ v) :=
  h.map (fun t => f ⬝ t) (Beta.appR f)

/-- Boolean selection: `B b x y` behaves like `b x y`, so `B T x y =β x` and `B F x y =β y`. -/
def B : Term := lam (lam (lam (var 2 ⬝ var 1 ⬝ var 0)))

theorem B_closed : B.Closed := by simp [B, Closed, Fresh]

theorem B_app {b x y : Term} : Conv (B ⬝ b ⬝ x ⬝ y) (b ⬝ x ⬝ y) := by
  unfold B
  let V : Term := var 2 ⬝ var 1 ⬝ var 0
  have h1 : Beta ((lam (lam (lam V)) ⬝ b) ⬝ x ⬝ y) (((lam (lam V)).inst b) ⬝ x ⬝ y) :=
    .appL y (.appL x (.root (lam (lam V)) b))
  let W : Term := V.subst (up (up (single b)))
  have h2 : Beta (((lam (lam V)).inst b) ⬝ x ⬝ y) (((lam W).inst x) ⬝ y) :=
    .appL y (.root (lam W) x)
  have h3 : Beta (((lam W).inst x) ⬝ y) ((W.subst (up (single x))).inst y) :=
    .root (W.subst (up (single x))) y
  have h4 : ((W.subst (up (single x))).inst y) = b ⬝ x ⬝ y := by
    unfold Tronci.Term.inst
    rw [Tronci.Term.subst_subst, Tronci.Term.subst_subst]
    simp [W, V, Tronci.Term.subst, Tronci.Term.up, Tronci.Term.single, Tronci.Term.rename,
      Tronci.Term.subst_rename, Tronci.Term.subst_id]
  exact (h1.conv.trans h2.conv).trans (h4 ▸ h3.conv)

theorem B_T (x y : Term) : Conv (B ⬝ T ⬝ x ⬝ y) x := by
  refine (B_app (b := T)).trans ?_
  unfold T
  have h1 : Beta (T ⬝ x) ((lam (var 1)).inst x) := .root (lam (var 1)) x
  have h2 : Beta ((lam (var 1)).inst x ⬝ y) ((x.rename Nat.succ).inst y) := by
    simpa [Tronci.Term.inst, Tronci.Term.subst, Tronci.Term.up, Tronci.Term.single, Tronci.Term.rename] using
      (.root (x.rename Nat.succ) y)
  have h3 : Conv ((x.rename Nat.succ).inst y) x := by
    rw [Tronci.Term.inst_shift]; exact Conv.refl x
  exact (h1.conv.map (· ⬝ y) (fun e => .appL y e)).trans (h2.conv.trans h3)

theorem B_F (x y : Term) : Conv (B ⬝ F ⬝ x ⬝ y) y := by
  refine (B_app (b := F)).trans ?_
  unfold F
  have h1 : Beta (F ⬝ x) ((lam (var 0)).inst x) := .root (lam (var 0)) x
  have h2 : Beta ((lam (var 0)).inst x ⬝ y) ((var 0).inst y) := by
    simpa [Tronci.Term.inst, Tronci.Term.subst, Tronci.Term.up, Tronci.Term.single, Tronci.Term.rename] using
      (.root (var 0) y)
  have h3 : ((var 0).inst y = y) := by simp [Tronci.Term.inst, Tronci.Term.subst, Tronci.Term.single]
  have h4 : Conv ((var 0).inst y) y := by rw [h3]; exact Conv.refl y
  exact (h1.conv.map (· ⬝ y) (fun e => .appL y e)).trans (h2.conv.trans h4)

/-- Successor on the paper's step-first numerals `c` (Def. 1(iv)). -/
def cs : Term := lam (lam (lam (var 1 ⬝ (var 2 ⬝ var 1 ⬝ var 0))))

theorem cs_closed : cs.Closed := by simp [cs, Closed, Fresh]

theorem cs_succ (k : Nat) : Conv (cs ⬝ c k) (c (k + 1)) := by
  unfold cs
  have h1 : Conv ((lam (lam (lam (var 1 ⬝ (var 2 ⬝ var 1 ⬝ var 0)))) ⬝ c k))
      (lam (lam (var 1 ⬝ (c k ⬝ var 1 ⬝ var 0)))) := by
    have e := (Beta.root (lam (lam (var 1 ⬝ (var 2 ⬝ var 1 ⬝ var 0)))) (c k)).conv
    simpa [Tronci.Term.inst, Tronci.Term.subst, Tronci.Term.up, Tronci.Term.single, Tronci.Term.rename, (c_closed k).rename _] using e
  have h2 : Conv (lam (lam (var 1 ⬝ (c k ⬝ var 1 ⬝ var 0))))
      (lam (lam (var 1 ⬝ iter (var 1) (var 0) k))) :=
    (c_iter k (var 1) (var 0)).map (fun t => lam (lam (var 1 ⬝ t)))
      (fun e => .lam (.lam (.appR (var 1) e)))
  exact h1.trans (by simpa [c, iter] using h2)

/-- Turing's fixed point combinator. -/
def θ : Term := (lam (lam (var 0 ⬝ (var 1 ⬝ var 1 ⬝ var 0)))) ⬝ (lam (lam (var 0 ⬝ (var 1 ⬝ var 1 ⬝ var 0))))

theorem θ_closed : θ.Closed := by simp [θ, Closed, Fresh]

theorem θ_self (f : Term) : Conv (θ ⬝ f) (f ⬝ (θ ⬝ f)) := by
  unfold θ
  let P : Term := lam (lam (var 0 ⬝ (var 1 ⬝ var 1 ⬝ var 0)))
  have hp : P.Closed := by simp [P, Closed, Fresh]
  have e1 : ((lam (var 0 ⬝ (var 1 ⬝ var 1 ⬝ var 0))).inst P) = lam (var 0 ⬝ ((P ⬝ P) ⬝ var 0)) := by
    simp [P, Tronci.Term.inst, Tronci.Term.subst, Tronci.Term.up, Tronci.Term.single, Tronci.Term.rename, hp.rename _]
  have c1 : Conv ((P ⬝ P) ⬝ f) (((lam (var 0 ⬝ (var 1 ⬝ var 1 ⬝ var 0))).inst P) ⬝ f) :=
    (Beta.appL f (Beta.root (lam (var 0 ⬝ (var 1 ⬝ var 1 ⬝ var 0))) P)).conv
  have c2 : Conv (((lam (var 0 ⬝ (var 1 ⬝ var 1 ⬝ var 0))).inst P) ⬝ f) ((var 0 ⬝ ((P ⬝ P) ⬝ var 0)).inst f) := by
    rw [e1]; exact (Beta.root (var 0 ⬝ ((P ⬝ P) ⬝ var 0)) f).conv
  have e3 : (var 0 ⬝ ((P ⬝ P) ⬝ var 0)).inst f = f ⬝ ((P ⬝ P) ⬝ f) := by
    simp [P, Tronci.Term.inst, Tronci.Term.subst, Tronci.Term.up, Tronci.Term.single, Tronci.Term.rename]
  have c3 : Conv ((var 0 ⬝ ((P ⬝ P) ⬝ var 0)).inst f) (f ⬝ ((P ⬝ P) ⬝ f)) := by
    exact e3 ▸ Conv.refl _
  exact (c1.trans c2).trans (by simpa [θ, P] using c3)

/-- The search body: `G h m y` tests `Δ (E ⬝ y) m`; if the test is `T` it returns `y`,
otherwise it recurses on `cs ⬝ y` through `h`. -/
def G (Δ E : Term) : Term :=
  lam (lam (lam (B ⬝ (Δ ⬝ (E ⬝ var 0) ⬝ var 1) ⬝ var 0
    ⬝ (var 2 ⬝ var 1 ⬝ (cs ⬝ var 0)))))

/-- The recursive search: `H ⬝ m ⬝ y` iterates `G` over the numerals past `y`. -/
def H (Δ E : Term) : Term := θ ⬝ G Δ E

/-- The separator: `D ⬝ M` returns the first-hit numeral for `M`. -/
def D (Δ E : Term) : Term := lam (H Δ E ⬝ var 0 ⬝ c 0)

theorem G_closed {Δ E : Term} (hΔ : Δ.Closed) (hE : E.Closed) : (G Δ E).Closed := by
  intro f
  simp [G, B, cs, Closed, Fresh, hΔ _, hE _, B_closed _, cs_closed _]

theorem H_closed {Δ E : Term} (hΔ : Δ.Closed) (hE : E.Closed) : (H Δ E).Closed := by
  intro f
  simp [H, θ, G, B, cs, Closed, Fresh, hΔ _, hE _, B_closed _, cs_closed _]

theorem D_closed {Δ E : Term} (hΔ : Δ.Closed) (hE : E.Closed) : (D Δ E).Closed := by
  intro f
  change (H Δ E ⬝ var 0 ⬝ c 0).Fresh (f + 1)
  exact ⟨⟨H_closed hΔ hE (f + 1), by change 0 ≠ f + 1; omega⟩, c_closed 0 (f + 1)⟩

/-- One iteration of `G` evaluates to its body on closed arguments. -/
theorem G_step {Δ E : Term} {h m y : Term} (hΔ : Δ.Closed) (hE : E.Closed)
    (hh : h.Closed) (hm : m.Closed) (hy : y.Closed) :
    Conv ((G Δ E) ⬝ h ⬝ m ⬝ y)
      (B ⬝ (Δ ⬝ (E ⬝ y) ⬝ m) ⬝ y ⬝ (h ⬝ m ⬝ (cs ⬝ y))) := by
  unfold G
  have cb : ∀ σ, B.subst σ = B := Tronci.Term.Closed.subst B_closed
  have cΔ : ∀ σ, Δ.subst σ = Δ := Tronci.Term.Closed.subst hΔ
  have cE : ∀ σ, E.subst σ = E := Tronci.Term.Closed.subst hE
  have ccs : ∀ σ, cs.subst σ = cs := Tronci.Term.Closed.subst cs_closed
  have ch : ∀ σ, h.subst σ = h := Tronci.Term.Closed.subst hh
  have cm : ∀ σ, m.subst σ = m := Tronci.Term.Closed.subst hm
  have chr : ∀ ρ, h.rename ρ = h := hh.rename
  have cmr : ∀ ρ, m.rename ρ = m := hm.rename
  let A : Term := B ⬝ (Δ ⬝ (E ⬝ var 0) ⬝ var 1) ⬝ var 0 ⬝ (var 2 ⬝ var 1 ⬝ (cs ⬝ var 0))
  have h1 : Beta ((lam (lam (lam A)) ⬝ h) ⬝ m ⬝ y) (((lam (lam A)).inst h) ⬝ m ⬝ y) :=
    .appL y (.appL m (.root (lam (lam A)) h))
  let A1 : Term := B ⬝ (Δ ⬝ (E ⬝ var 0) ⬝ var 1) ⬝ var 0 ⬝ (h ⬝ var 1 ⬝ (cs ⬝ var 0))
  have e1 : (lam (lam A)).inst h = lam (lam A1) := by
    simp [A, A1, Tronci.Term.inst, Tronci.Term.subst, Tronci.Term.up, Tronci.Term.single, Tronci.Term.rename, cb, cΔ, cE, ccs, chr]
  have h2 : Beta (((lam (lam A)).inst h) ⬝ m ⬝ y) (((lam A1).inst m) ⬝ y) := by
    rw [e1]; exact .appL y (.root (lam A1) m)
  let A2 : Term := B ⬝ (Δ ⬝ (E ⬝ var 0) ⬝ m) ⬝ var 0 ⬝ (h ⬝ m ⬝ (cs ⬝ var 0))
  have e2 : (lam A1).inst m = lam A2 := by
    simp [A1, A2, Tronci.Term.inst, Tronci.Term.subst, Tronci.Term.up, Tronci.Term.single, Tronci.Term.rename, cb, cΔ, cE, ccs, ch, cm, cmr]
  have h3 : Beta (((lam A1).inst m) ⬝ y) (A2.inst y) := by
    rw [e2]; exact .root A2 y
  have e3 : A2.inst y = B ⬝ (Δ ⬝ (E ⬝ y) ⬝ m) ⬝ y ⬝ (h ⬝ m ⬝ (cs ⬝ y)) := by
    simp [A2, Tronci.Term.inst, Tronci.Term.subst, Tronci.Term.single, Tronci.Term.rename, cb, cΔ, cE, ccs, ch, cm]
  have c3 : Conv (A2.inst y) (B ⬝ (Δ ⬝ (E ⬝ y) ⬝ m) ⬝ y ⬝ (h ⬝ m ⬝ (cs ⬝ y))) := by
    exact e3 ▸ Conv.refl _
  exact (h1.conv.trans (h2.conv.trans h3.conv)).trans c3

/-- One fold of the fixed point. -/
theorem H_unfold {Δ E : Term} {m y : Term} (hΔ : Δ.Closed) (hE : E.Closed)
    (hm : m.Closed) (hy : y.Closed) :
    Conv (H Δ E ⬝ m ⬝ y)
      (B ⬝ (Δ ⬝ (E ⬝ y) ⬝ m) ⬝ y ⬝ (H Δ E ⬝ m ⬝ (cs ⬝ y))) := by
  have fix : Conv (H Δ E) (G Δ E ⬝ H Δ E) := by
    simpa [H] using (θ_self (G Δ E))
  have k1 : Conv (H Δ E ⬝ m) (G Δ E ⬝ H Δ E ⬝ m) :=
    fix.map (· ⬝ m) (fun e => Beta.appL m e)
  have k2 : Conv (H Δ E ⬝ m ⬝ y) (G Δ E ⬝ H Δ E ⬝ m ⬝ y) :=
    k1.map (· ⬝ y) (fun e => Beta.appL y e)
  exact k2.trans (G_step hΔ hE (H_closed hΔ hE) hm hy)

/-! ## First-hit over the λ-enumeration -/

/-- The main result: `D` assigns to `d n` the first `k` with `E ⬝ c k =β d n`. -/
theorem firstHit (d : Nat → Term) (hd : IsNormalFamily d) {E : Term}
    (hE : IsEnumerator d E) {Δ : Term} (hΔ : IsDiscriminator d Δ) :
    ∃ (D : Term) (label : Nat → Nat), D.Closed ∧ (∀ n, Conv (D ⬝ d n) (c (label n))) ∧
      (∀ n, Conv (E ⬝ c (label n)) (d n)) := by
  classical
  obtain ⟨hEc, hEinto, hEonto⟩ := hE
  have hΔc : Δ.Closed := hΔ.1
  let σ : Nat → Nat := fun k => Classical.choose (hEinto k)
  have σ_spec : ∀ k, Conv (E ⬝ c k) (d (σ k)) := fun k => Classical.choose_spec (hEinto k)
  have σ_unique : ∀ k n, Conv (E ⬝ c k) (d n) → σ k = n := by
    intro k n h
    exact (hd.conv_iff (σ k) n).mp ((σ_spec k).symm.trans h)
  have σ_surj : ∀ n, ∃ k, σ k = n := by
    intro n
    obtain ⟨k, hk⟩ := hEonto n
    exact ⟨k, σ_unique k n hk⟩
  have closedEk : ∀ k, (E ⬝ c k).Closed := fun k f => ⟨hEc f, c_closed k f⟩
  have testT : ∀ k n, σ k = n → Conv (Δ ⬝ (E ⬝ c k) ⬝ d n) T := by
    intro k n e
    have memEK : Conv (E ⬝ c k) (d n) := by simpa [e] using σ_spec k
    have h := (isDiscriminator_iff hd Δ).1 hΔ
    exact (h.2 (E ⬝ c k) (d n) (closedEk k) (hd.closed n)
      ⟨σ k, σ_spec k⟩ ⟨n, Conv.refl _⟩).1 memEK
  have testF : ∀ k n, σ k ≠ n → Conv (Δ ⬝ (E ⬝ c k) ⬝ d n) F := by
    intro k n e
    have notmem : ¬ Conv (E ⬝ c k) (d n) := by
      intro me
      exact e (σ_unique k n me)
    have h := (isDiscriminator_iff hd Δ).1 hΔ
    exact (h.2 (E ⬝ c k) (d n) (closedEk k) (hd.closed n)
      ⟨σ k, σ_spec k⟩ ⟨n, Conv.refl _⟩).2 notmem
  letI := Classical.propDecidable
  let kstar : Nat → Nat := fun n => Nat.find (p := fun k => σ k = n) (σ_surj n)
  have kstar_spec : ∀ n, σ (kstar n) = n := by
    intro n
    simpa [kstar] using Nat.find_spec (σ_surj n)
  have kstar_min : ∀ n {k}, k < kstar n → σ k ≠ n := by
    intro n k hk
    simpa [kstar] using Nat.find_min (σ_surj n) hk
  have hbase (n : Nat) : Conv (H Δ E ⬝ d n ⬝ c (kstar n)) (c (kstar n)) := by
    let z : Term := H Δ E ⬝ d n ⬝ (cs ⬝ c (kstar n))
    have unfold := H_unfold hΔc hEc (hd.closed n) (c_closed (kstar n))
    have tf : Conv (Δ ⬝ (E ⬝ c (kstar n)) ⬝ d n) T := testT (kstar n) n (kstar_spec n)
    have step1 : Conv (B ⬝ (Δ ⬝ (E ⬝ c (kstar n)) ⬝ d n) ⬝ c (kstar n) ⬝ z)
        (B ⬝ T ⬝ c (kstar n) ⬝ z) :=
      tf.map (fun u => B ⬝ u ⬝ c (kstar n) ⬝ z) (fun e => .appL z (.appL (c (kstar n)) (.appR B e)))
    exact unfold.trans (step1.trans (B_T (c (kstar n)) z))
  have hdescend (n k : Nat) (hk : k < kstar n) :
      Conv (H Δ E ⬝ d n ⬝ c k) (H Δ E ⬝ d n ⬝ c (k + 1)) := by
    let z : Term := H Δ E ⬝ d n ⬝ (cs ⬝ c k)
    have unfold := H_unfold hΔc hEc (hd.closed n) (c_closed k)
    have tf : Conv (Δ ⬝ (E ⬝ c k) ⬝ d n) F := testF k n (kstar_min n hk)
    have step1 : Conv (B ⬝ (Δ ⬝ (E ⬝ c k) ⬝ d n) ⬝ c k ⬝ z)
        (B ⬝ F ⬝ c k ⬝ z) :=
      tf.map (fun u => B ⬝ u ⬝ c k ⬝ z) (fun e => .appL z (.appL (c k) (.appR B e)))
    have step2 : Conv (B ⬝ F ⬝ c k ⬝ z) z := B_F (c k) z
    have step3 : Conv (H Δ E ⬝ d n ⬝ (cs ⬝ c k)) (H Δ E ⬝ d n ⬝ c (k + 1)) :=
      (cs_succ k).map (fun t => H Δ E ⬝ d n ⬝ t) (fun e => .appR (H Δ E ⬝ d n) e)
    exact unfold.trans (step1.trans (step2.trans step3))
  have search : ∀ n k, k ≤ kstar n → Conv (H Δ E ⬝ d n ⬝ c k) (c (kstar n)) := by
    intro n k hk
    have aux : ∀ j, j ≤ kstar n → Conv (H Δ E ⬝ d n ⬝ c (kstar n - j)) (c (kstar n)) := by
      intro j
      induction j with
      | zero =>
        intro _
        simpa using hbase n
      | succ j ih =>
        intro hj
        have hgap : kstar n - (j + 1) < kstar n := by exact Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hj) (Nat.zero_lt_succ _)
        have arith : (kstar n - (j + 1)) + 1 = kstar n - j := by
          have hsub : kstar n - (j + 1) = Nat.pred (kstar n - j) := Nat.sub_succ (kstar n) j
          have hpos : 0 < kstar n - j := Nat.sub_pos_of_lt (Nat.lt_of_succ_le hj)
          rw [hsub]
          exact Nat.succ_pred_eq_of_pos hpos
        have step := hdescend n (kstar n - (j + 1)) hgap
        have step' : Conv (H Δ E ⬝ d n ⬝ c (kstar n - (j + 1))) (H Δ E ⬝ d n ⬝ c (kstar n - j)) := by
          simpa [arith] using step
        exact step'.trans (ih (Nat.le_trans (Nat.le_succ j) hj))
    have u : kstar n - (kstar n - k) = k := by
      exact Nat.sub_sub_self hk
    have hgap : kstar n - k ≤ kstar n := Nat.sub_le (kstar n) k
    have r := aux (kstar n - k) hgap
    simpa [u] using r
  have D_step : ∀ n, Conv (D Δ E ⬝ d n) (H Δ E ⬝ d n ⬝ c 0) := by
    intro n
    unfold D
    have hHsub : ∀ σ, (H Δ E).subst σ = H Δ E := Tronci.Term.Closed.subst (H_closed hΔc hEc)
    have hc0sub : ∀ σ, (c 0).subst σ = c 0 := Tronci.Term.Closed.subst (c_closed 0)
    have hdnsub : ∀ σ, (d n).subst σ = d n := Tronci.Term.Closed.subst (hd.closed n)
    have r := (Beta.root (H Δ E ⬝ var 0 ⬝ c 0) (d n)).conv
    simpa [Tronci.Term.inst, Tronci.Term.subst, Tronci.Term.single, hHsub, hc0sub, hdnsub] using r
  refine ⟨D Δ E, kstar, D_closed hΔc hEc, ?_, ?_⟩
  · intro n
    exact (D_step n).trans (search n 0 (Nat.zero_le (kstar n)))
  · intro n
    simpa [kstar_spec n] using σ_spec (kstar n)

end FirstHit
