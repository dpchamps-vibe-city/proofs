import Support.Tronci

/-!
KNOWN (calibration): K. Nour (1996), *An example of a non adequate numeral system*,
arXiv:0905.0551, §3, unnumbered theorem: “There is a non adequate numeral system.”
<https://arxiv.org/html/0905.0551v1#S3>. With the §2 definitions in `Support/Tronci.lean`,
this asks for distinct closed β-normal numerals with a closed successor and zero test
but no closed predecessor. Unlike `tronci_counterexample`, it makes no storage claim.

The successor printed in the arXiv text wraps the whole numeral rather than its second
component, so `S dₙ =β dₙ₊₁` fails on the paper's own numerals. The French summary puts
`pₙ` in `dₙ₊₁`, whereas English §3 puts `pₙ₊₁` there. For the English indexing,
`λn.⟨F, λx.(n F)⟩` is a successor at every index: `Nour.successor` in the accepted
`Submission.lean` proves it.
-/

open Tronci

theorem tronci_nonadequate_numeral_system : ∃ d : Nat → Term,
    IsNumeralSystem d ∧ ¬ IsAdequate d := by
  sorry
