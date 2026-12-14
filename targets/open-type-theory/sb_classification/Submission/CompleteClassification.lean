import Submission.StorageEquivalences
import Submission.QuotationImpliesSeparable
import Submission.SeparableImpliesDelta
import Submission.DeltaImpliesStorage
import Submission.AdequateImpliesSeparable
import Submission.SeparableImpliesAdequate
import Submission.StorageImpliesAdequacy
import Submission.AdequacyImpliesStorage
import Submission.StorageSuccessorImpliesFullAdequacy
import Submission.SeparableWithoutStorage
import Submission.DeltaWithoutSeparation
import Submission.StorageWithoutEnumeration
import Submission.EnumerationWithoutDelta
import Submission.TaggedUnion

/-!
# Complete classification of normal families

`Submission.Profiles` imports the original, shorter `sb_classification`. To keep
both versions usable together, assemble the extended result here under its own
name, using the same underlying implications, witnesses and tagged union.
-/

namespace SBComplete
open Tronci StatmanBarendregt SBProfiles

private theorem separate {d : Nat → Term} (hd : IsNormalFamily d)
    (h : HasStorageOperator d) : Separable d :=
  sb_quotation_implies_separable d hd ((sb_storage_equivalences d hd).2.mp h.krivine)

private theorem adequate_enum {d : Nat → Term} (hd : IsNormalFamily d) :
    HasAdequateEnumeration d ↔ HasStorageOperator d ∧ LambdaEnumerable d := by
  constructor
  · intro h
    have enum := h.lambdaEnumerable hd
    have delta := sb_separable_implies_delta d hd (sb_adequate_implies_separable d hd h)
    exact ⟨sb_delta_implies_storage d hd enum delta, enum⟩
  · rintro ⟨store, enum⟩
    exact sb_separable_implies_adequate d hd enum (separate hd store)

/-- Both obstructions persist, on opposite sides of the tagged union. -/
theorem neither : ∃ d : Nat → Term, IsNormalFamily d ∧
    ¬ (∃ Δ, IsDiscriminator d Δ) ∧ ¬ LambdaEnumerable d := by
  obtain ⟨a, ha, _, noDelta⟩ := sb_enumeration_without_delta
  obtain ⟨b, hb, _, noEnum⟩ := sb_storage_without_enumeration
  exact ⟨union a b, union_normal ha.normalFamily hb, mt (delta_left ha.normalFamily) noDelta,
    mt (enumerable_right ha.normalFamily hb) noEnum⟩

/-- Two decisive bits identify each profile. The implications determine the others. -/
theorem profiles (s p δ e : Prop) :
    (∃ d : Nat → Term, IsNormalFamily d ∧ (HasStorageOperator d ↔ s) ∧
      (Separable d ↔ p) ∧ ((∃ Δ, IsDiscriminator d Δ) ↔ δ) ∧ (LambdaEnumerable d ↔ e)) ↔
    ((s → p) ∧ (p → δ) ∧ (e → δ → s)) := by
  constructor
  · rintro ⟨d, hd, hs, hp, hδ, he⟩
    rw [← hs, ← hp, ← hδ, ← he]
    exact ⟨separate hd, sb_separable_implies_delta d hd, sb_delta_implies_storage d hd⟩
  rintro ⟨sp, pd, eds⟩
  by_cases hs : s
  · -- 1111 or 1110
    obtain ⟨d, hd, store, enum⟩ : ∃ d, IsNormalFamily d ∧ HasStorageOperator d ∧
        (LambdaEnumerable d ↔ e) := by
      by_cases he : e
      · exact ⟨church, church_normalFamily, church_hasStorageOperator, iff_of_true church_enumerable he⟩
      · obtain ⟨d, hd, h, hn⟩ := sb_storage_without_enumeration
        exact ⟨d, hd, h, iff_of_false hn he⟩
    have sep := separate hd store
    exact ⟨d, hd, iff_of_true store hs, iff_of_true sep (sp hs),
      iff_of_true (sb_separable_implies_delta d hd sep) (pd (sp hs)), enum⟩
  by_cases hδ : δ
  · -- 0110 or 0010: δ without storage excludes enumeration.
    obtain ⟨d, hd, noStore, sep, delta⟩ : ∃ d, IsNormalFamily d ∧ ¬ HasStorageOperator d ∧
        (Separable d ↔ p) ∧ (∃ Δ, IsDiscriminator d Δ) := by
      by_cases hp : p
      · obtain ⟨d, hd, h, hn⟩ := sb_separable_without_storage
        exact ⟨d, hd, hn, iff_of_true h hp, sb_separable_implies_delta d hd h⟩
      · obtain ⟨d, hd, h, hn⟩ := sb_delta_without_separation
        exact ⟨d, hd, mt (separate hd) hn, iff_of_false hn hp, h⟩
    exact ⟨d, hd, iff_of_false noStore hs, sep, iff_of_true delta hδ,
      iff_of_false (fun h => noStore (sb_delta_implies_storage d hd h delta)) (fun h => hs (eds h hδ))⟩
  · -- 0001 or 0000
    obtain ⟨d, hd, noDelta, enum⟩ : ∃ d, IsNormalFamily d ∧ ¬ (∃ Δ, IsDiscriminator d Δ) ∧
        (LambdaEnumerable d ↔ e) := by
      by_cases he : e
      · obtain ⟨d, hd, h, hn⟩ := sb_enumeration_without_delta
        exact ⟨d, hd.normalFamily, hn, iff_of_true h he⟩
      · obtain ⟨d, hd, hn, h⟩ := neither
        exact ⟨d, hd, hn, iff_of_false h he⟩
    have noSep := mt (sb_separable_implies_delta d hd) noDelta
    exact ⟨d, hd, iff_of_false (mt (separate hd) noSep) hs, iff_of_false noSep (mt pd hδ),
      iff_of_false noDelta hδ, enum⟩

private theorem given_order (d : Nat → Term) (hd : IsNumeralSystem d) :
    HasStorageOperator d ↔ IsAdequate d :=
  ⟨tronci_storage_implies_adequacy d hd, tronci_adequacy_implies_storage d hd⟩

theorem classification :
    (∀ d : Nat → Term, IsNormalFamily d →
      (HasStorageOperator d ↔ HasKrivineStorageOperator d) ∧
      (HasKrivineStorageOperator d ↔ ∃ Q, IsQuoter d Q) ∧
      (HasStorageOperator d → Separable d) ∧
      (Separable d → ∃ Δ, IsDiscriminator d Δ) ∧
      (LambdaEnumerable d → (∃ Δ, IsDiscriminator d Δ) → HasStorageOperator d) ∧
      (HasAdequateEnumeration d ↔ HasStorageOperator d ∧ LambdaEnumerable d)) ∧
    (∀ d : Nat → Term, IsNumeralSystem d → (HasStorageOperator d ↔ IsAdequate d)) ∧
    (∀ d : Nat → Term, IsNormalFamily d → (∃ S, IsSuccessor d S) → HasStorageOperator d →
      ∃ P Z, IsPredecessor d P ∧ IsZeroTest d Z) ∧
    (∃ d : Nat → Term, IsNormalFamily d ∧ Separable d ∧ ¬ HasStorageOperator d) ∧
    (∃ d : Nat → Term, IsNormalFamily d ∧ (∃ Δ, IsDiscriminator d Δ) ∧ ¬ Separable d) ∧
    (∃ d : Nat → Term, IsNormalFamily d ∧ HasStorageOperator d ∧ ¬ LambdaEnumerable d) ∧
    (∃ d : Nat → Term, IsNumeralSystem d ∧ LambdaEnumerable d ∧ ¬ ∃ Δ, IsDiscriminator d Δ) ∧
    (∀ s p δ e : Prop,
      (∃ d : Nat → Term, IsNormalFamily d ∧ (HasStorageOperator d ↔ s) ∧
        (Separable d ↔ p) ∧ ((∃ Δ, IsDiscriminator d Δ) ↔ δ) ∧ (LambdaEnumerable d ↔ e)) ↔
      ((s → p) ∧ (p → δ) ∧ (e → δ → s))) ∧
    (∀ d : Nat → Term, IsNumeralSystem d → (IsAdequate d ↔ ∃ Δ, IsDiscriminator d Δ)) := by
  refine ⟨?_, given_order, tronci_storage_successor_implies_full_adequacy,
    sb_separable_without_storage, sb_delta_without_separation, sb_storage_without_enumeration,
    sb_enumeration_without_delta, profiles, ?_⟩
  · intro d hd
    obtain ⟨proper, quote⟩ := sb_storage_equivalences d hd
    exact ⟨proper, quote, separate hd, sb_separable_implies_delta d hd,
      sb_delta_implies_storage d hd, adequate_enum hd⟩
  · intro d hd
    exact (given_order d hd).symm.trans
      ⟨fun h => sb_separable_implies_delta d hd.normalFamily (separate hd.normalFamily h),
        sb_delta_implies_storage d hd.normalFamily hd.lambdaEnumerable⟩

end SBComplete
