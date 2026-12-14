import Submission.Equality

/-! The shared form of `tronci_storage_implies_adequacy`, using the library's
factored meter, equality test and successor search. The original standalone
workspace retains its historical proof and helper modules. -/

open Tronci

theorem tronci_storage_implies_adequacy :
    ∀ d : Nat → Term, IsNumeralSystem d → HasStorageOperator d → IsAdequate d := by
  rintro d hd ⟨O, ho⟩
  obtain ⟨Δ, _, hΔ⟩ := Machine.equalityFor O
  obtain ⟨S, hs⟩ := hd.successor
  exact Machine.search (hΔ d hd.normal hd.closed hd.distinct ho) hd.closed hs
