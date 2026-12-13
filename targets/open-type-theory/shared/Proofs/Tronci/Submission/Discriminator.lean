import Support.TronciQuote
import Submission.Equality

/-! The equality test of `Equality.lean`, stated as a Church discriminator. -/

namespace Tronci.Machine
open Term

/-- A single closed term works simultaneously for all normal families stored by `O`. -/
theorem discriminatorFor (O : Term) : ∃ Δ : Term, ∀ d : Nat → Term,
    IsNormalFamily d → IsStorageOperator d O → IsDiscriminator d Δ := by
  obtain ⟨Δ, closed, test⟩ := equalityFor O
  exact ⟨Δ, fun d hd ho => ⟨closed, test d hd.normal hd.closed hd.distinct ho⟩⟩

end Tronci.Machine
