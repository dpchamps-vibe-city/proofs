import Support.StatmanBarendregt

/-!
KNOWN project witness: separability (Statman–Barendregt 2005, Def. 6) does not imply
proper storage (Nour 1997, §3.1) without a λ-enumerator.

The accepted `sb_delta_without_storage` proves only δ, not separability, in its judged
statement. Its family is separated by `λx. x T`: `TaggedIdentity.project` (the lemma
`SBDelta.Tagged.project` in `Submission/TaggedIdentity.lean`) gives `dᵢ T =β cᵢ` for
any choice of payloads. This stronger witness is needed in `sb_classification`.
-/

open Tronci StatmanBarendregt

theorem sb_separable_without_storage :
    ∃ d : Nat → Term, IsNormalFamily d ∧ Separable d ∧ ¬ HasStorageOperator d := by
  sorry
