import Submission.MeterReplay

/-! Storage implies adequacy. Two passes of a compiled storage program
supply an input-dependent stack bound; a sliding window then reads back
the exact stored representative. -/

open Tronci

theorem tronci_storage_implies_adequacy :
    ∀ d : Nat → Term, IsNumeralSystem d → HasStorageOperator d → IsAdequate d := by
  exact fun _ hd hs => Machine.Meter.sufficient hd hs
