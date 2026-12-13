import Submission.Separation

/-!
Smullyan's problem (TLCA #4), negative direction. Based on the leftmost-innermost
invariant of Takuma Imamura, arXiv:2609.21765v2, §§2–3. Here divergent computations
are represented by joinability classes of calls, rather than infinite traces.
-/

open BOmega

theorem bomega_fpc_not_exists : ¬ ∃ Y : Term, Y.Closed ∧ IsFixedPointCombinator Y := by
  rintro ⟨Y, hY, hfix⟩
  exact Machine.separate hY 0 ((isFixedPointCombinator_iff hY).mp hfix)
