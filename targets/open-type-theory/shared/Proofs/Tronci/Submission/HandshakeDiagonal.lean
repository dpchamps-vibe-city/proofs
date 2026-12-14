import Submission.Handshake
import Submission.Delta
import Mathlib.Tactic.DeriveCountable

/-!
# Diagonalisation: the application graph is necessary too

Give candidate i two places. A failure of totality uses one place and a
separate filler tag. A failure of proper colouring uses *the same* tag for
both endpoints; the discriminator tests the lock of one against the key of
the other. Neither the choice of the endpoints nor that of the tag has to
be programmable. Distinctness follows from the discriminator equations.
-/
deriving instance Countable for Tronci.Term

namespace SBHandshake
open Tronci Tronci.Term StatmanBarendregt SBDelta

private def triple (i : Nat) (m n : Term) := lam (var 0 ⬝ c i ⬝ m ⬝ n)

private def tag := lam (lam (lam (var 2)))
private def left := lam (lam (lam (var 1)))
private def right := lam (lam (lam (var 0)))

private def compareBody (x y : Term) :=
  eqNum ⬝ (x ⬝ tag) ⬝ (y ⬝ tag) ⬝ (x ⬝ left ⬝ (y ⬝ right)) ⬝ F
private def compareTerm := lam (lam (compareBody (var 1) (var 0)))

private theorem compareClosed : compareTerm.Closed := by
  intro i
  simp only [compareTerm, compareBody, Fresh]
  exact ⟨⟨⟨⟨eqNum_closed _, by simp [tag, Fresh]⟩, by simp [tag, Fresh]⟩,
    by simp [left, right, Fresh]⟩, by simp [F, Fresh]⟩

private theorem compareRun {x : Term} (hx : x.Closed) (y : Term) :
    Conv (compareTerm ⬝ x ⬝ y) (compareBody x y) := by
  apply Conv.trans (Beta.appL _ (.root _ _)).conv
  simp only [inst, compareBody, subst, up, single, hx.rename]
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, hx.subst]
  exact .refl _

private theorem numNormal (i : Nat) : (c i).Normal := by
  suffices (iter (var 1) (var 0) i).Normal by
    intro _ h; cases h with | lam h => cases h with | lam h => exact this _ h
  induction i with
  | zero => intro _ e; cases e
  | succ _ ih =>
    intro _ e; cases e with
    | appL _ e => cases e
    | appR _ e => exact ih _ e

private structure Entry (i : Nat) where
  k : Nat
  m : Term
  n : Term
  row : k / 2 = i
  fits : Fits m n

namespace Entry
variable {i j : Nat} (a : Entry i) (b : Entry j)

private def value := triple a.k a.m a.n

private theorem closed : a.value.Closed :=
  fun _ => ⟨⟨⟨Nat.zero_ne_add_one _, c_closed a.k _⟩, a.fits.1 _⟩, a.fits.2.2.1 _⟩

private theorem normal : a.value.Normal := by
  intro _ e
  cases e with | lam e => cases e with
    | appR _ e => exact a.fits.2.2.2.1 _ e
    | appL _ e => cases e with
      | appR _ e => exact a.fits.2.1 _ e
      | appL _ e => cases e with
        | appR _ e => exact numNormal _ _ e
        | appL _ e => cases e

private theorem expose (p : Term) : Conv (a.value ⬝ p) (p ⬝ c a.k ⬝ a.m ⬝ a.n) := by
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, (c_closed _).subst, a.fits.1.subst, a.fits.2.2.1.subst]
  exact .refl _

private theorem getTag : Conv (a.value ⬝ tag) (c a.k) := by
  apply (a.expose tag).trans
  apply Conv.trans (Beta.appL _ (.appL _ (.root _ _))).conv
  simp only [inst, subst, up, single, (c_closed _).rename]
  apply Conv.trans (Beta.appL _ (.root _ _)).conv
  simp only [inst, subst, (c_closed _).subst]
  simpa only [inst, (c_closed _).subst] using (Beta.root (c a.k) a.n).conv

private theorem getLeft : Conv (a.value ⬝ left) a.m := by
  apply (a.expose left).trans
  exact (Beta.appL a.n (.appL a.m (.root _ _))).conv.trans (boolTrue _ _)

private theorem getRight : Conv (a.value ⬝ right) a.n := by
  apply (a.expose right).trans
  exact (Beta.appL a.n (.appL a.m (.root _ _))).conv.trans (boolFalse _ _)

private theorem check : Conv (compareTerm ⬝ a.value ⬝ b.value)
    (if a.k = b.k then a.m ⬝ b.n else F) := by
  apply (compareRun a.closed _).trans
  have nums := (a.getTag.map (fun x => eqNum ⬝ x ⬝ (b.value ⬝ tag))
    (fun e => .appL _ (.appR _ e))).trans
    ((b.getTag.map (app (eqNum ⬝ c a.k)) (Beta.appR _)).trans (eqNum_conv _ _))
  apply Conv.trans (nums.map (fun z => z ⬝ (a.value ⬝ left ⬝ (b.value ⬝ right)) ⬝ F)
    (fun e => .appL _ (.appL _ e)))
  split
  · exact (boolTrue _ _).trans ((a.getLeft.map (· ⬝ _) (Beta.appL _)).trans
      (b.getRight.map (app _) (Beta.appR _)))
  · exact boolFalse _ _

private theorem self : Conv (compareTerm ⬝ a.value ⬝ a.value) T := by
  apply (a.check a).trans
  rw [ite_eq_left rfl]; exact a.fits.2.2.2.2

private theorem apart (ne : i ≠ j) : Conv (compareTerm ⬝ a.value ⬝ b.value) F := by
  have h : a.k ≠ b.k := fun e => ne (a.row.symm.trans ((congrArg (· / 2) e).trans b.row))
  simpa [h] using a.check b
end Entry

private def wrap (D : Term) (i : Nat) := lam (lam (D ⬝ triple (2*i) (var 2) (var 1)))

private theorem wrapClosed {D : Term} (hc : D.Closed) (i : Nat) : (wrap D i).Closed := by
  intro f
  simp only [wrap, triple, Fresh]
  exact ⟨hc _, ⟨⟨⟨by omega, c_closed _ _⟩, by omega⟩, by omega⟩⟩

private theorem wrapRun {D : Term} (hc : D.Closed) (i : Nat) {m n : Term} (h : Fits m n) :
    Conv (wrap D i ⬝ m ⬝ n) (D ⬝ triple (2*i) m n) := by
  apply Conv.trans (Beta.appL _ (.root _ _)).conv
  simp only [inst, subst, triple, up, single, hc.subst, (c_closed _).subst, h.1.rename, rename]
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, up, single, hc.subst, (c_closed _).subst, h.1.subst, h.2.2.1.rename]
  exact .refl _

private def Block (i : Nat) (D : Term) (a b : Entry i) : Prop :=
  Conv (compareTerm ⬝ a.value ⬝ b.value) F ∧ Conv (compareTerm ⬝ b.value ⬝ a.value) F ∧
  (D.Closed → (∀ k, ¬ Conv (D ⬝ a.value) (c k)) ∨ Conv (D ⬝ a.value) (D ⬝ b.value))

private theorem block (bad : ¬ ∃ P, Paints P) (i : Nat) (D : Term) :
    ∃ a b : Entry i, Block i D a b := by
  have single {m n} (h : Fits m n)
      (miss : D.Closed → ∀ k, ¬ Conv (D ⬝ triple (2*i) m n) (c k)) :
      ∃ a b : Entry i, Block i D a b := by
    let a : Entry i := ⟨2*i, m, n, by omega, h⟩
    let b : Entry i := ⟨2*i+1, m, n, by omega, h⟩
    exact ⟨a, b, by simpa [a,b] using a.check b, by simpa [a,b] using b.check a,
      fun hd => .inl (miss hd)⟩
  by_cases hd : D.Closed
  · by_cases total : ∀ m n, Fits m n → ∃ k, Conv (wrap D i ⬝ m ⬝ n) (c k)
    · apply Classical.byContradiction
      intro no
      refine bad ⟨wrap D i, wrapClosed hd i, total, ?_⟩
      intro m n u v fit fit' mv un eq
      let a : Entry i := ⟨2*i, m, n, by omega, fit⟩
      let b : Entry i := ⟨2*i, u, v, by omega, fit'⟩
      apply no
      refine ⟨a,b,(a.check b).trans ?_, (b.check a).trans ?_, fun _ => .inr ?_⟩
      · rw [ite_eq_left rfl]; exact mv
      · rw [ite_eq_left rfl]; exact un
      · exact (wrapRun hd i fit).symm.trans (eq.trans (wrapRun hd i fit'))
    · obtain ⟨m,hm⟩ := Classical.not_forall.mp total
      obtain ⟨n,hn⟩ := Classical.not_forall.mp hm
      obtain ⟨fit,none⟩ := Classical.not_imp.mp hn
      exact single fit (fun _ k e => none ⟨k, (wrapRun hd i fit).trans e⟩)
  · have h : Fits (lam T) T := by
      have tn : T.Normal := by
        intro _ e; cases e with | lam e => cases e with | lam e => cases e
      refine ⟨by simp [T,Closed,Fresh], ?_, by simp [T,Closed,Fresh], tn, (Beta.root _ _).conv⟩
      intro _ e; cases e with | lam e => exact tn _ e
    exact single h (fun h => (hd h).elim)

/-- A row for each candidate, not an effective enumeration of the chosen pairs. -/
theorem diagonal (bad : ¬ ∃ P, Paints P) :
    ∃ d : Nat → Term, IsNormalFamily d ∧ (∃ Δ, IsDiscriminator d Δ) ∧ ¬ Separable d := by
  let _ : Nonempty Term := ⟨T⟩
  obtain ⟨program,onto⟩ := exists_surjective_nat Term
  have existsRows (i : Nat) : ∃ r : Bool → Entry i, Block i (program i) (r false) (r true) := by
    obtain ⟨a,b,h⟩ := block bad i (program i)
    exact ⟨fun q => if q then b else a, h⟩
  obtain ⟨r,hr⟩ := Classical.skolem.mp existsRows
  let cell (i : Nat) (q : Bool) := (r i q).value
  let d (j : Nat) := cell (j/2) (decide (j%2 = 1))
  have test : IsDiscriminator d compareTerm := by
    refine ⟨compareClosed, fun m n => ?_⟩
    by_cases e : m = n
    · subst n; rw [ite_eq_left rfl]; exact Entry.self _
    rw [ite_eq_right e]
    by_cases s : m/2 = n/2
    · dsimp only [d]; rw [s]
      rcases Nat.mod_two_eq_zero_or_one m with hm|hm <;>
        rcases Nat.mod_two_eq_zero_or_one n with hn|hn
      · omega
      · simpa [hm,hn] using (hr (n/2)).1
      · simpa [hm,hn] using (hr (n/2)).2.1
      · omega
    · exact Entry.apart _ _ s
  refine ⟨d, ⟨fun _ => Entry.normal _, fun _ => Entry.closed _, ?_⟩, ⟨_, test⟩, ?_⟩
  · intro i j h
    exact Classical.byContradiction fun ne => not_discriminator_of_conv (d := d) ne
      (h ▸ .refl _) _ test
  · rintro ⟨D,hD,label,inj,out⟩
    obtain ⟨i,rfl⟩ := onto D
    have a := out (2*i)
    have b := out (2*i+1)
    simp [d,show (2*i)/2 = i by omega,show (2*i+1)/2 = i by omega,
      show (2*i+1)%2 = 1 by omega] at a b
    rcases (hr i).2.2 hD with miss|eq
    · exact miss _ a
    · have same := inj ((c_conv_iff _ _).mp (a.symm.trans (eq.trans b)))
      omega

theorem characterization :
    (∀ d : Nat → Term, IsNormalFamily d → (∃ Δ, IsDiscriminator d Δ) → Separable d) ↔
      ∃ P, Paints P := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨d,hd,t,n⟩ := diagonal bad
    exact n (h d hd t)
  · rintro ⟨_,p⟩ _ h ⟨_,t⟩
    exact separate p h t

end SBHandshake
