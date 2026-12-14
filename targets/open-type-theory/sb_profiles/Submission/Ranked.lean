import Submission.Basic
import Submission.Delta
import Submission.FirstHit
import Mathlib.Order.OrderIsoNat

/-!
# Choosing one enumeration position per class

A separator need not give positions in `E` at all. First obtain a discriminator,
then use first-hit search to get labels that `E` decodes. Order the classes by
these new labels. Only the proof uses the permutation; the λ-programs use `E`
and the new indexer.
-/

namespace SBEnum
open Tronci Tronci.Term Tronci.Machine StatmanBarendregt SBDelta

/-- Compare the separator's labels, whether or not they are enumeration positions. -/
theorem discriminator {d : Nat → Term} (hc : ∀ n, (d n).Closed) (hs : Separable d) :
    ∃ Δ, IsDiscriminator d Δ := by
  obtain ⟨D, hD, label, inj, out⟩ := hs
  let Δ := lam (lam (eqNum ⬝ (D ⬝ var 1) ⬝ (D ⬝ var 0)))
  refine ⟨Δ, fun i => ⟨⟨eqNum_closed _, hD _, by simp [Fresh]⟩, hD _, by simp [Fresh]⟩, ?_⟩
  intro m n
  have run : Conv (Δ ⬝ d m ⬝ d n) (eqNum ⬝ (D ⬝ d m) ⬝ (D ⬝ d n)) := by
    apply Conv.trans (Beta.appL _ (.root _ _)).conv
    simp only [inst, subst, up, single, hD.subst, (hc m).rename]
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, hD.subst, (hc m).subst]
    exact .refl _
  apply run.trans
  apply (both (r eqNum (out m)) (out n)).trans
  simpa only [inj.eq_iff] using eqNum_conv (label m) (label n)

/-- `f n` is the position selected for `e n`. Positions can have arbitrarily
large gaps. All outputs of `E` must be accounted for, including at the gaps. -/
structure Ranked (e : Nat → Term) (f : Nat → Nat) (E D : Term) : Prop where
  mono : StrictMono f
  enumClosed : E.Closed
  indexClosed : D.Closed
  into : ∀ k, ∃ n, Conv (E ⬝ c k) (e n)
  encode : ∀ n, Conv (D ⬝ e n) (c (f n))
  decode : ∀ n, Conv (E ⬝ c (f n)) (e n)

/-- Pull the increasing enumeration of the range back along the injection. -/
theorem sortPositions {g : Nat → Nat} (inj : Function.Injective g) :
    ∃ p : Nat → Nat, Function.Bijective p ∧ StrictMono (g ∘ p) := by
  let : Infinite (Set.range g) := (Set.infinite_range_of_injective inj).to_subtype
  let a := Nat.Subtype.orderIsoOfNat (Set.range g)
  let p := a.toEquiv.trans (Equiv.ofInjective g inj).symm
  have eq (n) : g (p n) = (a n).val := Equiv.apply_ofInjective_symm inj (a n)
  refine ⟨p, p.bijective, ?_⟩
  intro m n h
  simp only [Function.comp_apply, eq]
  exact a.strictMono h

/-- Convert a possibly repetitive enumerator into a ranked presentation.
The matching equation returned by `firstHit` suffices; minimality is not needed. -/
theorem ranked {d : Nat → Term} (hd : IsNormalFamily d) {E Δ : Term}
    (he : IsEnumerator d E) (hΔ : IsDiscriminator d Δ) :
    ∃ (p : Nat → Nat) (D : Term) (f : Nat → Nat),
      Function.Bijective p ∧ Ranked (d ∘ p) f E D := by
  obtain ⟨D, g, hD, enc, dec⟩ := FirstHit.firstHit d hd he hΔ
  have inj : Function.Injective g := by
    intro m n h
    apply (hd.conv_iff m n).mp
    exact (dec m).symm.trans (by rw [h]; exact dec n)
  obtain ⟨p, bij, mono⟩ := sortPositions inj
  refine ⟨p, D, g ∘ p, bij, mono, he.1, hD, ?_, fun n => enc (p n), fun n => dec (p n)⟩
  intro k
  obtain ⟨i, hi⟩ := he.2.1 k
  obtain ⟨n, rfl⟩ := bij.2 i
  exact ⟨n, hi⟩

end SBEnum
