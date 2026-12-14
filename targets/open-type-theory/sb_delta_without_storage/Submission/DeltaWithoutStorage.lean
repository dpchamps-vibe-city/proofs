import Submission.TaggedIdentity
import Submission.TermListing

/-!
# Church's delta without proper storage

List all terms, hence all closed candidates. At tag `i` choose one of the two
payloads that candidate `i` fails to store. The discriminator sees only the
tag; the choice of payload need not be effective.
-/
open Tronci SBDelta.Tagged

theorem sb_delta_without_storage :
    ∃ d : Nat → Term, IsNormalFamily d ∧ (∃ Δ, IsDiscriminator d Δ) ∧ ¬ HasStorageOperator d := by
  obtain ⟨program, onto⟩ := Term.exists_listing
  obtain ⟨pick, fails⟩ := Classical.skolem.mp (fun i => missed (program i) i)
  refine ⟨fun i => row i (pick i), family pick, ⟨delta, discriminator pick⟩, ?_⟩
  rintro ⟨O, hO⟩
  obtain ⟨i, rfl⟩ := onto O
  exact fails i (((isStorageOperator_iff _ _).mp hO).2 i)
