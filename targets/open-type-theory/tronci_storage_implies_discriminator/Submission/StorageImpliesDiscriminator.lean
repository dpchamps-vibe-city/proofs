import Submission.Discriminator

/-! Proper storage implies a Church discriminator, without any operations on the family. -/

open Tronci

theorem tronci_storage_implies_discriminator :
    ∀ d : Nat → Term, IsNormalFamily d → HasStorageOperator d → ∃ Δ, IsDiscriminator d Δ := by
  rintro d hd ⟨O, ho⟩
  obtain ⟨Δ, test⟩ := Machine.discriminatorFor O
  exact ⟨Δ, test d hd ho⟩
