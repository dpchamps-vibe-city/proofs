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

/-!
# Storage and the Statman–Barendregt conditions

The first clause concerns the set of β-classes. The next two keep the supplied
order, and the last four witnesses show where converses fail.
-/
open Tronci StatmanBarendregt

theorem sb_classification :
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
    (∃ d : Nat → Term, IsNumeralSystem d ∧ LambdaEnumerable d ∧ ¬ ∃ Δ, IsDiscriminator d Δ) := by
  refine ⟨?_, fun d hd => ⟨tronci_storage_implies_adequacy d hd, tronci_adequacy_implies_storage d hd⟩,
    tronci_storage_successor_implies_full_adequacy, sb_separable_without_storage,
    sb_delta_without_separation, sb_storage_without_enumeration, sb_enumeration_without_delta⟩
  intro d hd
  obtain ⟨proper, quote⟩ := sb_storage_equivalences d hd
  have separate : HasStorageOperator d → Separable d :=
    fun h => sb_quotation_implies_separable d hd (quote.mp (proper.mp h))
  have discriminate := sb_separable_implies_delta d hd
  have store := sb_delta_implies_storage d hd
  refine ⟨proper, quote, separate, discriminate, store, ?_⟩
  constructor
  · intro adequate
    have enum := adequate.lambdaEnumerable hd
    exact ⟨store enum (discriminate (sb_adequate_implies_separable d hd adequate)), enum⟩
  · rintro ⟨storage, enum⟩
    exact sb_separable_implies_adequate d hd enum (separate storage)
