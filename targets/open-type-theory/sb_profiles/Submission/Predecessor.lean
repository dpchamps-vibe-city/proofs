import Support.TronciQuote
import Submission.Equality

/-! The successor search of `Equality.lean`, stated for a Church discriminator. -/

namespace Tronci

/-- A discriminator and a successor suffice on any family of closed terms. -/
theorem IsDiscriminator.predecessor {d : Nat → Term} {Δ S : Term}
    (h : IsDiscriminator d Δ) (closed : ∀ n, (d n).Closed) (hs : IsSuccessor d S) :
    ∃ P, IsPredecessor d P := Machine.search h.2 closed hs

end Tronci
