import Mathlib
import Support.StatmanBarendregt

/-!
# Quotation implies separability (Statman–Barendregt 2005, Def. 6)

**Project extension:** a uniform quoter `Q` (extension (c) of
`tronci_storage_iff_quotation`) makes the normal family separable in the sense of
Statman–Barendregt 2005 Def. 6, with no enumerator and no operations on the family,
and without claiming Theorem 20 of the paper.

Plan. `Q` returns a Church-encoded syntax tree of the normal form `d n`
(`Support.TronciQuote.syntaxCode`). We run that code over three *closed* handlers
that read it as the ordinary de Bruijn data of a Church combinator: variable `3i`,
application `3·pair+2`, abstraction `3·code+1`, with the injective pairing
`pair(a,b) = 2^a·(2b+1)`. Each arithmetic step is Church-definable from addition
alone (`Support.Tronci.church`, `churchSucc`, ··). The resulting Church numeral is
β-convertible to `church (treeCode (d n))`, hence `flip_church` gives the
Statman–Barendregt numeral `c (treeCode (d n))`. Injectivity of `treeCode` is
proved by parity (powers of two carry the exponent) and by the mod-3 separation of
the three tags.
-/

open Tronci Tronci.Term StatmanBarendregt

namespace SBQuote

private theorem convArg {u v : Term} (h : Conv u v) (a : Term) : Conv (u ⬝ a) (v ⬝ a) :=
  h.map (fun t => t ⬝ a) (fun {x y : Term} (e : Beta x y) => Beta.appL a e)

/-! ## An injective Church label for the syntax tree -/

private theorem odd_not_even {n : Nat} (h : Odd n) : ¬ Even n := by
  rintro ⟨k, hk⟩; obtain ⟨l, hl⟩ := h; omega

/-- Equal products of a power of two and an odd part force equal exponents. -/
private theorem exp_of_odd_mul_eq {a c : Nat} {o o' : Nat} (ho : Odd o) (ho' : Odd o')
    (h : 2^a * o = 2^c * o') : a = c := by
  revert c o o' ho ho' h
  induction a with
  | zero =>
    intro c o o' ho ho' h
    cases c with
    | zero => rfl
    | succ c =>
      exfalso
      apply (odd_not_even ho)
      refine ⟨2^c * o', ?_⟩
      calc
        o = 2^0 * o := by norm_num
        _ = 2^(c+1) * o' := h
        _ = (2 * 2^c) * o' := by rw [pow_succ']
        _ = 2 * (2^c * o') := by rw [mul_assoc]
        _ = 2^c * o' + 2^c * o' := by rw [two_mul]
  | succ a ih =>
    intro c o o' ho ho' h
    cases c with
    | zero =>
      exfalso
      apply (odd_not_even ho')
      refine ⟨2^a * o, ?_⟩
      calc
        o' = 2^0 * o' := by norm_num
        _ = 2^(a+1) * o := by simpa using h.symm
        _ = (2 * 2^a) * o := by rw [pow_succ']
        _ = 2 * (2^a * o) := by rw [mul_assoc]
        _ = 2^a * o + 2^a * o := by rw [two_mul]
    | succ c =>
      have hl : 2 * (2^a * o) = 2^(a+1) * o := by
        rw [pow_succ', mul_assoc]
      have hr : 2 * (2^c * o') = 2^(c+1) * o' := by
        rw [pow_succ', mul_assoc]
      have hc : 2^a * o = 2^c * o' :=
        Nat.mul_left_cancel (by norm_num : 0 < 2) (hl.trans (h.trans hr.symm))
      exact congrArg Nat.succ (ih ho ho' hc)

/-- `treePair a b = 2^a * (2b+1)`: the pairing kept injective by powers of two. -/
private def treePair (a b : Nat) : Nat := 2^a * (2*b + 1)

private theorem treePair_inj {a b c d : Nat} (h : treePair a b = treePair c d) : a = c ∧ b = d := by
  unfold treePair at h
  have hac : a = c := exp_of_odd_mul_eq ⟨b, rfl⟩ ⟨d, rfl⟩ h
  subst a
  have hob : 2*b + 1 = 2*d + 1 := Nat.mul_left_cancel (by positivity : 0 < 2^c) h
  clear h
  constructor
  · rfl
  · omega

/-- Numeric code of a de Bruijn tree: `var ↦ 3i`, `app ↦ 3·pair+2`, `lam ↦ 3·code+1`. -/
private def treeCode : Term → Nat
  | var i => 3 * i
  | app s t => 3 * treePair (treeCode s) (treeCode t) + 2
  | lam t => 3 * treeCode t + 1

private theorem treeCode_injective : Function.Injective treeCode := by
  intro t
  induction t with
  | var i =>
    intro u
    cases u with
    | var j => intro h; exact congrArg var (by simp [treeCode] at h; omega)
    | lam t => intro h; exfalso; simp [treeCode] at h; omega
    | app s t => intro h; exfalso; simp [treeCode] at h; omega
  | lam t ih =>
    intro u
    cases u with
    | var j => intro h; exfalso; simp [treeCode] at h; omega
    | lam t' =>
      intro h
      exact congrArg lam (ih (by simp [treeCode] at h; omega))
    | app s' t' => intro h; exfalso; simp [treeCode] at h; omega
  | app s t ihs iht =>
    intro u
    cases u with
    | var j => intro h; exfalso; simp [treeCode] at h; omega
    | lam t' => intro h; exfalso; simp [treeCode] at h; omega
    | app s' t' =>
      intro h
      have hp' : treePair (treeCode s) (treeCode t) = treePair (treeCode s') (treeCode t') := by
        simp [treeCode] at h; omega
      obtain ⟨h1, h2⟩ := treePair_inj hp'
      exact congrArg₂ app (ihs h1) (iht h2)

/-! ## Church arithmetic (Nour base-first numerals) -/

/-- Addition on the base-first numerals of `Support.Tronci`. -/
def addN : Term := lam (lam (lam (lam (var 3 ⬝ (var 2 ⬝ var 1 ⬝ var 0) ⬝ var 0))))

private theorem addN_closed : addN.Closed := by
  simp [addN, Closed, Fresh]

private theorem renamedInst (t u : Term) : (t.rename Nat.succ).subst (single u) = t := by
  rw [subst_rename]
  exact subst_id t

private theorem closed_subst {t : Term} (ht : t.Closed) (σ : Nat → Term) : t.subst σ = t := ht.subst σ

/-- `addN m n z s ≃β m (n z s) s`. -/
private theorem addN_config (m n : Nat) (z s : Term) :
    Conv (addN ⬝ church m ⬝ church n ⬝ z ⬝ s)
      (church m ⬝ (church n ⬝ z ⬝ s) ⬝ s) := by
  have r1 : Conv (addN ⬝ church m)
      (lam (lam (lam (church m ⬝ (var 2 ⬝ var 1 ⬝ var 0) ⬝ var 0)))) := by
    simpa [addN, inst, subst, up, single, rename, (church_closed m).rename, (church_closed m).subst]
      using (Beta.root (lam (lam (lam (var 3 ⬝ (var 2 ⬝ var 1 ⬝ var 0) ⬝ var 0)))) (church m)).conv
  have e1 := convArg r1 (church n)
  have r2 : Conv ((lam (lam (lam (church m ⬝ (var 2 ⬝ var 1 ⬝ var 0) ⬝ var 0)))) ⬝ church n)
      (lam (lam (church m ⬝ (church n ⬝ var 1 ⬝ var 0) ⬝ var 0))) := by
    simpa [inst, subst, up, single, rename, (church_closed n).rename, (church_closed m).subst, (church_closed n).subst, (church_closed m).rename]
      using (Beta.root (lam (lam (church m ⬝ (var 2 ⬝ var 1 ⬝ var 0) ⬝ var 0))) (church n)).conv
  have e2 := convArg (e1.trans r2) z
  have k1 : Conv (((lam (lam (church m ⬝ (church n ⬝ var 1 ⬝ var 0) ⬝ var 0))) ⬝ z))
      (lam (church m ⬝ (church n ⬝ (z.rename Nat.succ) ⬝ var 0) ⬝ var 0)) := by
    simpa [inst, subst, up, single, rename, (church_closed m).subst, (church_closed n).subst]
      using (Beta.root (lam (church m ⬝ (church n ⬝ var 1 ⬝ var 0) ⬝ var 0)) z).conv
  have e3 := convArg (e2.trans k1) s
  have k2 : Conv (((lam (church m ⬝ (church n ⬝ (z.rename Nat.succ) ⬝ var 0) ⬝ var 0)) ⬝ s))
      (church m ⬝ (church n ⬝ z ⬝ s) ⬝ s) := by
    simpa [inst, subst, up, single, rename, renamedInst, (church_closed m).subst, (church_closed n).subst]
      using (Beta.root (church m ⬝ (church n ⬝ (z.rename Nat.succ) ⬝ var 0) ⬝ var 0) s).conv
  exact e3.trans k2

private theorem iter_conv {s : Term} {X Y : Term} (h : Conv X Y) (n : Nat) : Conv (iter s X n) (iter s Y n) := by
  induction n with
  | zero => simpa [iter] using h
  | succ n ih => simpa [iter] using (ih.map (fun t => s ⬝ t) (fun {x y : Term} (e : Beta x y) => Beta.appR s e))

private theorem iter_iter (s z : Term) (m n : Nat) : iter s (iter s z n) m = iter s z (m + n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih => simp [Nat.succ_add, iter, ih]

/-- Church addition: `conv (addN ⬝ church m ⬝ church n) (church (m + n))`. -/
private theorem addN_conv (m n : Nat) : Conv (addN ⬝ church m ⬝ church n) (church (m + n)) := by
  have body : Conv (church m ⬝ (church n ⬝ var 1 ⬝ var 0) ⬝ var 0) (iter (var 0) (var 1) (m + n)) := by
    have b1 : Conv (church m ⬝ (church n ⬝ var 1 ⬝ var 0) ⬝ var 0)
        (iter (var 0) (church n ⬝ var 1 ⬝ var 0) m) := (church_headRed m (church n ⬝ var 1 ⬝ var 0) (var 0)).conv
    have b2 : Conv (iter (var 0) (church n ⬝ var 1 ⬝ var 0) m)
        (iter (var 0) (iter (var 0) (var 1) n) m) := iter_conv (church_headRed n (var 1) (var 0)).conv m
    have b3 : Conv (iter (var 0) (iter (var 0) (var 1) n) m) (iter (var 0) (var 1) (m + n)) := by
      simpa [iter_iter] using (Conv.refl _)
    exact b1.trans (b2.trans b3)
  have twolam : Conv (addN ⬝ church m ⬝ church n)
      (lam (lam (church m ⬝ (church n ⬝ var 1 ⬝ var 0) ⬝ var 0))) := by
    have r1 : Conv (addN ⬝ church m)
        (lam (lam (lam (church m ⬝ (var 2 ⬝ var 1 ⬝ var 0) ⬝ var 0)))) := by
      simpa [addN, inst, subst, up, single, rename, (church_closed m).rename, (church_closed m).subst]
        using (Beta.root (lam (lam (lam (var 3 ⬝ (var 2 ⬝ var 1 ⬝ var 0) ⬝ var 0)))) (church m)).conv
    have e1 := convArg r1 (church n)
    have r2 : Conv ((lam (lam (lam (church m ⬝ (var 2 ⬝ var 1 ⬝ var 0) ⬝ var 0)))) ⬝ church n)
        (lam (lam (church m ⬝ (church n ⬝ var 1 ⬝ var 0) ⬝ var 0))) := by
      simpa [inst, subst, up, single, rename, (church_closed n).rename, (church_closed m).subst, (church_closed n).subst, (church_closed m).rename]
        using (Beta.root (lam (lam (church m ⬝ (var 2 ⬝ var 1 ⬝ var 0) ⬝ var 0))) (church n)).conv
    exact e1.trans r2
  exact twolam.trans ((body.map (fun t => lam (lam t)) (fun {x y : Term} (e : Beta x y) => Beta.lam (Beta.lam e))))

/-- Doubling on the numerals: `λv. addN v v`. -/
def doubleNum : Term := lam (addN ⬝ var 0 ⬝ var 0)

private theorem doubleNum_closed : doubleNum.Closed := by
  simp [doubleNum, Closed, Fresh, addN]

private theorem doubleNum_conv (k : Nat) : Conv (doubleNum ⬝ church k) (church (2 * k)) := by
  have cfg : Conv (doubleNum ⬝ church k) (addN ⬝ church k ⬝ church k) := by
    simpa [doubleNum, inst, subst, up, single, rename, closed_subst addN_closed, addN_closed.rename, (church_closed k).rename, (church_closed k).subst]
      using (Beta.root (addN ⬝ var 0 ⬝ var 0) (church k)).conv
  have hk : k + k = 2 * k := by omega
  exact cfg.trans (by simpa [hk] using addN_conv k k)

/-- Successor on the numerals; `Support.Tronci.church_successor`. -/
def succN : Term := churchSucc

private theorem succN_closed : succN.Closed := by
  simpa [succN] using church_successor.1

/-- Triple on the numerals: `λm. addN (addN m m) m`. -/
def mul3N : Term := lam (addN ⬝ (addN ⬝ var 0 ⬝ var 0) ⬝ var 0)

private theorem mul3N_closed : mul3N.Closed := by
  simp [mul3N, Closed, Fresh, addN]

private theorem mul3N_conv (m : Nat) : Conv (mul3N ⬝ church m) (church (3 * m)) := by
  have cfg : Conv (mul3N ⬝ church m) (addN ⬝ (addN ⬝ church m ⬝ church m) ⬝ church m) := by
    simpa [mul3N, inst, subst, up, single, rename, closed_subst addN_closed, addN_closed.rename, (church_closed m).rename, (church_closed m).subst]
      using (Beta.root (addN ⬝ (addN ⬝ var 0 ⬝ var 0) ⬝ var 0) (church m)).conv
  have inner : Conv (addN ⬝ church m ⬝ church m) (church (m + m)) := addN_conv m m
  have out1 : Conv (addN ⬝ (addN ⬝ church m ⬝ church m) ⬝ church m) (addN ⬝ church (m + m) ⬝ church m) :=
    inner.map (fun t => addN ⬝ t ⬝ church m) (fun {a b : Term} (e : Beta a b) => Beta.appL (church m) (Beta.appR addN e))
  have out2 := addN_conv (m + m) m
  have hkk : ((m + m) + m) = 3 * m := by omega
  exact cfg.trans ((out1.trans out2).trans (by simpa [hkk] using (Conv.refl _)))

/-- `a (succN (doubleNum b)) doubleNum`, i.e. `2^a * (2b+1)`. -/
def pairN : Term := lam (lam (var 1 ⬝ (succN ⬝ (doubleNum ⬝ var 0)) ⬝ doubleNum))

private theorem pairN_closed : pairN.Closed := by
  simp [pairN, Closed, Fresh, succN, doubleNum, churchSucc, addN]

private theorem pairN_config (m n : Nat) :
    Conv (pairN ⬝ church m ⬝ church n)
      (church m ⬝ (succN ⬝ (doubleNum ⬝ church n)) ⬝ doubleNum) := by
  have r1 : Conv (pairN ⬝ church m)
      (lam (church m ⬝ (succN ⬝ (doubleNum ⬝ var 0)) ⬝ doubleNum)) := by
    simpa [pairN, inst, subst, up, single, rename, closed_subst succN_closed, closed_subst doubleNum_closed, closed_subst pairN_closed, (church_closed m).rename, (church_closed m).subst]
      using (Beta.root (lam (var 1 ⬝ (succN ⬝ (doubleNum ⬝ var 0)) ⬝ doubleNum)) (church m)).conv
  have e1 := convArg r1 (church n)
  have r2 : Conv ((lam (church m ⬝ (succN ⬝ (doubleNum ⬝ var 0)) ⬝ doubleNum)) ⬝ church n)
      (church m ⬝ (succN ⬝ (doubleNum ⬝ church n)) ⬝ doubleNum) := by
    simpa [inst, subst, up, single, rename, renamedInst, closed_subst succN_closed, closed_subst doubleNum_closed, closed_subst addN_closed, (church_closed n).subst, (church_closed m).subst]
      using (Beta.root (church m ⬝ (succN ⬝ (doubleNum ⬝ var 0)) ⬝ doubleNum) (church n)).conv
  exact e1.trans r2

/-- Applying `doubleNum` k times to `church b` yields the numeral for `2^k * b`. -/
private theorem pow2_iter (k b : Nat) : Conv (iter doubleNum (church b) k) (church (2^k * b)) := by
  induction k with
  | zero => simpa [iter, pow_zero, Nat.one_mul] using (Conv.refl _)
  | succ k ih =>
    have step1 : Conv (iter doubleNum (church b) (k + 1)) (doubleNum ⬝ iter doubleNum (church b) k) := by
      simpa [iter] using (Conv.refl _)
    have step2 : Conv (doubleNum ⬝ iter doubleNum (church b) k) (doubleNum ⬝ church (2^k * b)) := by
      exact ih.map (fun t => doubleNum ⬝ t) (fun {x y : Term} (e : Beta x y) => Beta.appR doubleNum e)
    have step3 := doubleNum_conv (2^k * b)
    have step4 : Conv (church (2 * (2^k * b))) (church (2^(k+1) * b)) := by
      have hkk : 2 * (2^k * b) = 2^(k+1) * b := by
        rw [pow_succ]
        ac_rfl
      simpa [hkk] using (Conv.refl _)
    exact step1.trans (step2.trans (step3.trans step4))

/-- The pairing operator on numerals computes `2^a * (2b+1)`. -/
private theorem pairN_conv (m n : Nat) : Conv (pairN ⬝ church m ⬝ church n) (church (2^m * (2*n+1))) := by
  let B : Term := succN ⬝ (doubleNum ⬝ church n)
  have hB : Conv B (church (2*n + 1)) := by
    have h1 := (doubleNum_conv n).map (fun t => succN ⬝ t) (fun {x y : Term} (e : Beta x y) => Beta.appR succN e)
    exact h1.trans (church_successor.2 (2*n))
  have cfg := pairN_config m n
  have mid : Conv (church m ⬝ B ⬝ doubleNum) (church (2^m * (2*n+1))) := by
    have hred := (church_headRed m B doubleNum).conv
    have hmid := iter_conv (s := doubleNum) hB m
    exact hred.trans (hmid.trans (pow2_iter m (2*n+1)))
  exact cfg.trans (by simpa [B] using mid)

/-! ## Fold handlers and the separator -/

/-- Variable handler (`*3`), abstraction handler (`*3 + 1`), application handler
(`*3 · pair + 2`). Under `λv.λa.λl` of the code, the three handler arguments bind in
the order (var, app, lam), matching `codeBody`'s uses of `var 2`, `var 1`, `var 0`. -/
private def H : Term := mul3N
private def F : Term := lam (succN ⬝ (mul3N ⬝ var 0))
private def G : Term := lam (lam (succN ⬝ (succN ⬝ (mul3N ⬝ (pairN ⬝ var 1 ⬝ var 0)))))

private theorem H_closed : H.Closed := mul3N_closed

private theorem F_closed : F.Closed := by
  simp [F, Closed, Fresh, succN, churchSucc, mul3N, addN]

private theorem G_closed : G.Closed := by
  simp [G, Closed, Fresh, succN, churchSucc, mul3N, addN, pairN, doubleNum]

private theorem H_conv (i : Nat) : Conv (H ⬝ church i) (church (3 * i)) := mul3N_conv i

private theorem F_conv (a : Nat) : Conv (F ⬝ church a) (church (3 * a + 1)) := by
  have cfg : Conv (F ⬝ church a) (succN ⬝ (mul3N ⬝ church a)) := by
    simpa [F, inst, subst, up, single, rename, closed_subst succN_closed, closed_subst mul3N_closed, (church_closed a).rename, (church_closed a).subst]
      using (Beta.root (succN ⬝ (mul3N ⬝ var 0)) (church a)).conv
  have h1 := (mul3N_conv a).map (fun t => succN ⬝ t) (fun {x y : Term} (e : Beta x y) => Beta.appR succN e)
  exact cfg.trans (h1.trans (church_successor.2 (3 * a)))

private theorem G_conv (a b : Nat) : Conv (G ⬝ church a ⬝ church b) (church (3 * treePair a b + 2)) := by
  have cfg : Conv (G ⬝ church a ⬝ church b)
      (succN ⬝ (succN ⬝ (mul3N ⬝ (pairN ⬝ church a ⬝ church b)))) := by
    have r1 : Conv (G ⬝ church a)
        (lam (succN ⬝ (succN ⬝ (mul3N ⬝ (pairN ⬝ church a ⬝ var 0))))) := by
      simpa [G, inst, subst, up, single, rename, closed_subst G_closed, closed_subst succN_closed, closed_subst mul3N_closed, closed_subst pairN_closed, (church_closed a).rename, (church_closed a).subst]
        using (Beta.root (lam (succN ⬝ (succN ⬝ (mul3N ⬝ (pairN ⬝ var 1 ⬝ var 0))))) (church a)).conv
    have e1 := convArg r1 (church b)
    have r2 : Conv ((lam (succN ⬝ (succN ⬝ (mul3N ⬝ (pairN ⬝ church a ⬝ var 0))))) ⬝ church b)
        (succN ⬝ (succN ⬝ (mul3N ⬝ (pairN ⬝ church a ⬝ church b)))) := by
      simpa [inst, subst, up, single, rename, closed_subst succN_closed, closed_subst mul3N_closed, closed_subst pairN_closed, (church_closed a).subst, (church_closed b).subst, renamedInst]
        using (Beta.root (succN ⬝ (succN ⬝ (mul3N ⬝ (pairN ⬝ church a ⬝ var 0)))) (church b)).conv
    exact e1.trans r2
  have h1 := (pairN_conv a b).map (fun t => succN ⬝ (succN ⬝ (mul3N ⬝ t)))
    (fun {x y : Term} (e : Beta x y) => Beta.appR succN (Beta.appR succN (Beta.appR mul3N e)))
  have h2 := (mul3N_conv (treePair a b)).map (fun t => succN ⬝ (succN ⬝ t))
    (fun {x y : Term} (e : Beta x y) => Beta.appR succN (Beta.appR succN e))
  have h3 := (church_successor.2 (3 * treePair a b)).map (fun t => succN ⬝ t)
    (fun {x y : Term} (e : Beta x y) => Beta.appR succN e)
  have h4 := church_successor.2 (3 * treePair a b + 1)
  have hkk : (3 * treePair a b + 1) + 1 = 3 * treePair a b + 2 := by omega
  have parse4 : Conv (succN ⬝ church (3 * treePair a b + 1)) (church (3 * treePair a b + 2)) := by
    simpa [hkk, succN] using h4
  exact cfg.trans (h1.trans (h2.trans (h3.trans parse4)))

/-- The guarded fold of a syntax code over the three handlers. -/
def foldBody (F G H : Term) : Term → Term
  | var i => H ⬝ church i
  | app s t => G ⬝ foldBody F G H s ⬝ foldBody F G H t
  | lam t => F ⬝ foldBody F G H t

/-- Simultaneous substitution on the three handler positions of `codeBody`. -/
def sub3 (h g f : Term) : Nat → Term
  | 0 => f
  | 1 => g
  | 2 => h
  | i + 3 => var i

private theorem foldBody_subst {F G H : Term} (t : Term) :
    (codeBody t).subst (sub3 H G F) = foldBody F G H t := by
  induction t with
  | var i => simp [codeBody, foldBody, sub3, subst, rename, (church_closed i).subst]
  | app s t ihs iht => simp [codeBody, foldBody, sub3, subst, ihs, iht]
  | lam t ih => simp [codeBody, foldBody, sub3, subst, ih]

/-- The substitution built by three sequential instantiations is the simultaneous one. -/
private theorem sub3_inst (u : Term) (F G H : Term) :
    ((u.subst (up (up (single H)))).subst (up (single G))).subst (single F) = u.subst (sub3 H G F) := by
  rw [subst_subst, subst_subst]
  congr 1
  funext i
  dsimp [sub3]
  cases i with
  | zero => simp [subst, up, single]
  | succ i =>
    cases i with
    | zero => simp [subst, up, single, subst_rename, subst_id]
    | succ i =>
      cases i with
      | zero => simp [subst, up, single, rename, subst_rename, subst_id]
      | succ _ => simp [subst, up, single, rename, renamedInst]

/-- Applying all three handlers to a syntax code realizes the guarded fold. -/
private theorem syntaxCode_fold {F G H : Term} (t : Term) :
    Conv (syntaxCode t ⬝ H ⬝ G ⬝ F) (foldBody F G H t) := by
  let u := codeBody t
  let u₁ := (lam u).subst (up (single H))
  let u₂ := (u.subst (up (up (single H)))).subst (up (single G))
  have s₁ : Conv (syntaxCode t ⬝ H) (lam u₁) :=
    (Beta.root (lam (lam u)) H).conv
  have s₂ : Conv (lam u₁ ⬝ G) (lam u₂) := (Beta.root u₁ G).conv
  have s₃ : Conv (lam u₂ ⬝ F) (u₂.inst F) := (Beta.root u₂ F).conv
  have out : u₂.inst F = foldBody F G H t :=
    (sub3_inst u F G H).trans (foldBody_subst t)
  rw [← out]
  exact (convArg (convArg s₁ G) F).trans ((convArg s₂ F).trans s₃)

/-- The guarded fold of the code of `t` produces the numeral for the code of `t`. -/
private theorem foldBody_conv {F G H : Term}
    (hF : ∀ a : Nat, Conv (F ⬝ church a) (church (3 * a + 1)))
    (hG : ∀ a b : Nat, Conv (G ⬝ church a ⬝ church b) (church (3 * treePair a b + 2)))
    (hH : ∀ i : Nat, Conv (H ⬝ church i) (church (3 * i))) :
    ∀ t : Term, Conv (foldBody F G H t) (church (treeCode t)) := by
  intro t
  induction t with
  | var i => exact hH i
  | lam t ih =>
    change Conv (F ⬝ foldBody F G H t) (church (treeCode (t.lam)))
    have m1 : Conv (F ⬝ foldBody F G H t) (F ⬝ church (treeCode t)) :=
      ih.map (fun x => F ⬝ x) (fun {x y : Term} (e : Beta x y) => Beta.appR F e)
    exact m1.trans (hF (treeCode t))
  | app s t ihs iht =>
    change Conv (G ⬝ foldBody F G H s ⬝ foldBody F G H t) (church (treeCode (s ⬝ t)))
    have m1 : Conv (G ⬝ foldBody F G H s ⬝ foldBody F G H t)
        (G ⬝ church (treeCode s) ⬝ foldBody F G H t) :=
      ihs.map (fun x => G ⬝ x ⬝ foldBody F G H t) (fun {x y : Term} (e : Beta x y) => Beta.appL (foldBody F G H t) (Beta.appR G e))
    have m2 : Conv (G ⬝ church (treeCode s) ⬝ foldBody F G H t)
        (G ⬝ church (treeCode s) ⬝ church (treeCode t)) :=
      iht.map (fun x => G ⬝ church (treeCode s) ⬝ x) (fun {x y : Term} (e : Beta x y) => Beta.appR (G ⬝ church (treeCode s)) e)
    exact (m1.trans m2).trans (hG (treeCode s) (treeCode t))

/-- The separator built from a quoter: read the tree and fold handlers into a label. -/
def sepD (Q : Term) : Term := lam (flipArgs ⬝ (Q ⬝ var 0 ⬝ H ⬝ G ⬝ F))

/-- Uniform quotation provides a separator in the sense of Statman–Barendregt Def. 6,
without any enumerator or numeral operations on the family. -/
private theorem sepD_closed (Q : Term) (hQ : Q.Closed) : (sepD Q).Closed := by
  intro f
  change (flipArgs ⬝ (Q ⬝ var 0 ⬝ H ⬝ G ⬝ F)).Fresh (f + 1)
  constructor
  · exact flipArgs_closed (f + 1)
  · constructor
    · constructor
      · constructor
        · constructor
          · exact hQ (f + 1)
          · exact Nat.zero_ne_add_one f
        · exact H_closed (f + 1)
      · exact G_closed (f + 1)
    · exact F_closed (f + 1)

/-- Uniform quotation provides a separator in the sense of Statman–Barendregt Def. 6,
without any enumerator or numeral operations on the family. -/
theorem _root_.sb_quotation_implies_separable :
    ∀ d : Nat → Term, IsNormalFamily d → (∃ Q, IsQuoter d Q) → Separable d := by
  intro d hd ⟨Q, hQ⟩
  have hinj : Function.Injective (fun n => treeCode (d n)) := by
    intro m n h
    exact hd.distinct (treeCode_injective h)
  have hout : ∀ n : Nat, Conv (sepD Q ⬝ d n) (c (treeCode (d n))) := by
    intro n
    have hq : Conv (Q ⬝ d n) (syntaxCode (d n)) := hQ.2 n (d n) (Conv.refl _)
    have hout : Conv (Q ⬝ d n ⬝ H ⬝ G ⬝ F) (church (treeCode (d n))) := by
      have hq' : Conv (Q ⬝ d n ⬝ H ⬝ G ⬝ F) (syntaxCode (d n) ⬝ H ⬝ G ⬝ F) :=
        convArg (convArg (convArg hq H) G) F
      exact hq'.trans ((syntaxCode_fold (F := F) (G := G) (H := H) (d n)).trans
        (foldBody_conv (hF := F_conv) (hG := G_conv) (hH := H_conv) (d n)))
    have j0 : Conv (flipArgs ⬝ (Q ⬝ d n ⬝ H ⬝ G ⬝ F)) (flipArgs ⬝ church (treeCode (d n))) :=
      hout.map (fun t => flipArgs ⬝ t) (fun {x y : Term} (e : Beta x y) => Beta.appR flipArgs e)
    have start : Conv (sepD Q ⬝ d n) (flipArgs ⬝ (Q ⬝ d n ⬝ H ⬝ G ⬝ F)) := by
      simpa [sepD, inst, subst, up, single, rename, flipArgs_closed.subst, hQ.1.subst, F_closed.subst, G_closed.subst, H_closed.subst]
        using (Beta.root (flipArgs ⬝ (Q ⬝ var 0 ⬝ H ⬝ G ⬝ F)) (d n)).conv
    exact start.trans (j0.trans (flip_church (treeCode (d n))))
  exact ⟨sepD Q, ⟨sepD_closed Q hQ.1, ⟨fun n => treeCode (d n), hinj, hout⟩⟩⟩

end SBQuote
