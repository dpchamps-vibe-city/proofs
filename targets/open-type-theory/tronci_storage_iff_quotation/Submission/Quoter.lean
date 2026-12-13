import Submission.Reader
import Submission.Normalize
import Submission.Recode

namespace Tronci.Machine
open Term Queries Window Expr

/-- The quoter is uniform even in the choice of family stored by `O`.
It reads `u`, normalizes the syntax, then folds it into the required code. -/
theorem quoterFor (O : Term) : ∃ Q : Term, ∀ d : Nat → Term,
    (∀ n, (d n).Normal) → (∀ n, (d n).Closed) → IsStorageOperator d O → IsQuoter d Q := by
  obtain ⟨R, read⟩ := Meter.reader O
  let E := fn 1 (val Tree.recode ◇ (val Tree.normalize ◇ (val R ◇ arg 0)))
  obtain ⟨Q, closed, applyQ⟩ := close₁ E
  refine ⟨Q, fun d hn hc ho => (isQuoter_iff d Q).mpr ⟨closed, fun n => ?_⟩⟩
  obtain ⟨co, store⟩ := (isStorageOperator_iff d O).mp ho
  obtain ⟨u, cu, conv, run⟩ := store n
  have rawCode := read co _ _ (hn n) (hc n) cu conv
    (initial_run (hc n) (fun θ h => run θ h _)) (run _ conv _)
  apply applyQ _ _ (hc n) (syntaxCode_closed _)
  simp only [E, fn, apply_bind, eval0, eval, push, rawCode,
    Tree.normalize_eq conv (hn n), Tree.recode_eq]

end Tronci.Machine
