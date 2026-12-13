import Support.TronciKrivine

/-!
KNOWN (calibration): every proper storage operator is itself a Krivine storage operator.
See Nour (1997), §3.1, definition and remark (arXiv:0905.0574), and *On Storage Operators*,
§3 “Definition (final)” and §5 “proper” (arXiv:0905.1099).

Open siblings: `tronci_krivine_storage_implies_adequacy` and `tronci_krivine_counterexample`.
-/

open Tronci

theorem tronci_krivine_of_proper :
    ∀ (d : Nat → Term) (O : Term), IsStorageOperator d O → IsKrivineStorageOperator d O := by
  intro d O h
  exact h.krivine
