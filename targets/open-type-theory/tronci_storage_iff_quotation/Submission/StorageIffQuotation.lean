import Submission.Quoter
import Submission.StoreTree

/-! Proper storage is equivalent to uniform quotation. Neither construction
requires injectivity, a successor or an enumeration algorithm. -/

open Tronci

theorem tronci_storage_iff_quotation :
    ∀ d : Nat → Term, IsNormalFamily d → (HasStorageOperator d ↔ ∃ Q, IsQuoter d Q) := by
  intro d hd
  constructor
  · rintro ⟨O, ho⟩
    obtain ⟨Q, hQ⟩ := Machine.quoterFor O
    exact ⟨Q, hQ d hd.normal hd.closed ho⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨_, Storage.storage_of_quoter hd.closed hQ⟩
