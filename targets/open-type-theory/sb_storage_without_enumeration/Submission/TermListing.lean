import Support.Tronci
import Mathlib.Tactic.DeriveCountable

/-! A common listing for the diagonal constructions. It lists syntax, not β-classes. -/

namespace Tronci.Term

deriving instance Countable for Tronci.Term

theorem exists_listing : ∃ E : Nat → Term, Function.Surjective E := by
  let _ : Nonempty Term := ⟨var 0⟩
  exact exists_surjective_nat Term

end Tronci.Term
