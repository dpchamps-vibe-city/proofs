import Submission.TaggedIdentity
import Submission.TermListing

/-!
# Separability without proper storage

Strengthen the tagged-pair witness for `sb_delta_without_storage`. First projection
recovers the index, even when the choice of payload is not computable.
-/
open Tronci Tronci.Term StatmanBarendregt SBDelta.Tagged

/-- The same closed projection separates every choice of one pair per tag. -/
theorem SBDelta.Tagged.separator (pick : Nat → Bool) :
    IsSeparator (fun i => row i (pick i)) (lam (var 0 ⬝ T)) := by
  refine ⟨by simp [Closed, Fresh, T], id, Function.injective_id, fun i => ?_⟩
  exact (Beta.root (var 0 ⬝ T) (row i (pick i))).conv.trans (project i (pick i))

theorem sb_separable_without_storage :
    ∃ d : Nat → Term, IsNormalFamily d ∧ Separable d ∧ ¬ HasStorageOperator d := by
  obtain ⟨program, onto⟩ := Term.exists_listing
  obtain ⟨pick, fails⟩ := Classical.skolem.mp (fun i => missed (program i) i)
  refine ⟨fun i => row i (pick i), family pick, ⟨_, separator pick⟩, ?_⟩
  rintro ⟨O, hO⟩
  obtain ⟨i, rfl⟩ := onto O
  exact fails i (((isStorageOperator_iff _ _).mp hO).2 i)
