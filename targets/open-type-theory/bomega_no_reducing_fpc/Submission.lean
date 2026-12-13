import Support.BOmega

/-!
Known result, used for calibration (Statman 1993; McCune–Wos 1991, as cited by TLCA #4):
no applicative combination of `B` and `ω` is a reducing fixed point combinator, i.e.
satisfies `Y x ↠ x (Y x)`.

Definitions: `Support/BOmega.lean`.
-/

open BOmega

theorem bomega_no_reducing_fpc : ¬ ∃ Y : Term, Y.Closed ∧ IsReducingFixedPointCombinator Y := by
  sorry
