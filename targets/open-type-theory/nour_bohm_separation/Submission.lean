import Submission.Bohm

/-!
KNOWN: Böhm's separation theorem as stated in Nour, arXiv:0905.0755 §2.
Calibration for `nour_two_function_counterexample` (via §3, Lemma 1).
-/

open Tronci Nour

theorem nour_bohm_separation (U V : Term) (cu : U.Closed) (cv : V.Closed)
    (nu : BetaEtaNormal U) (nv : BetaEtaNormal V) (ne : U ≠ V) :
    ∃ B : Term, B.Closed ∧ Conv (B ⬝ U) T ∧ Conv (B ⬝ V) F := by
  exact Bohm.separate U V cu cv nu nv ne
