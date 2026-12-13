import Support.BOmega

/-!
OPEN (Smullyan 1985; TLCA #4), positive direction: some applicative combination of `B` and
`ω` is a fixed point combinator, `Y x = x (Y x)` up to convertibility.
The opposite direction is the target `bomega_fpc_not_exists`.

Definitions: `Support/BOmega.lean`.
-/

open BOmega

theorem bomega_fpc_exists : ∃ Y : Term, Y.Closed ∧ IsFixedPointCombinator Y := by
  sorry
