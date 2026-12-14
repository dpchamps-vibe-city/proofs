import Submission.Discriminator
import Submission.Predecessor

/-! Use the same storage-derived discriminator for both operations in the given order. -/

open Tronci

theorem tronci_storage_successor_implies_full_adequacy :
    ∀ d : Nat → Term, IsNormalFamily d → (∃ S, IsSuccessor d S) → HasStorageOperator d →
      ∃ P Z, IsPredecessor d P ∧ IsZeroTest d Z := by
  rintro d hd ⟨S, hs⟩ ⟨O, ho⟩
  obtain ⟨Δ, test⟩ := Machine.discriminatorFor O
  have hΔ := test d hd ho
  obtain ⟨P, hp⟩ := hΔ.predecessor hd.closed hs
  exact ⟨P, Δ ⬝ d 0, hp, hΔ.zeroTest (hd.closed 0)⟩
