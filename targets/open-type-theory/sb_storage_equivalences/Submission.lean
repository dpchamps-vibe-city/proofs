import Support.TronciKrivine
import Support.TronciQuote
import Submission.KReader
import Submission.StoreTree
import Submission.Recode

/-!
# Storage equivalences on normal families

Every proper operator is Krivine. The converse holds for existence, not for individual
operators (`exists_krivine_not_proper_church`). From a Krivine operator `O`, `KRead.reader`
and `Tree.recode` give a quoter `Q` for the normal forms, even on open presentations.
`Storage.fromQuoter Q` is proper; `O` need not be.

This project extension uses proof lemmas from `tronci_storage_iff_quotation` and
`tronci_krivine_storage_implies_adequacy`, without a successor, zero test or enumerator
for `d`. For the storage definitions see Nour 1997 §3.1 and *On Storage Operators* §§3–5.
-/

open Tronci
open Tronci.Machine
open Expr

theorem sb_storage_equivalences :
    ∀ d : Nat → Term, IsNormalFamily d →
      (HasStorageOperator d ↔ HasKrivineStorageOperator d) ∧
      (HasKrivineStorageOperator d ↔ ∃ Q, IsQuoter d Q) := by
  intro d hd

  -- Krivine storage delivers a uniform quotation for the normal forms.
  have krivine_quoter : HasKrivineStorageOperator d → ∃ Q, IsQuoter d Q := by
    intro h
    obtain ⟨O, hO⟩ := h
    obtain ⟨co, store⟩ := (isKrivineStorageOperator_iff d O).mp hO
    -- Fix the reader and close its composition with the re-encoder before choosing n or θ.
    obtain ⟨Q₀, read⟩ := Machine.KRead.reader O co
    let E := fn 1 (val Tronci.Machine.Tree.recode ◇ (val Q₀ ◇ arg 0))
    obtain ⟨Q, closed, applyQ⟩ := close₁ E
    refine ⟨Q, closed, fun n θ hconv => ?_⟩
    have hn := hd.normal n
    have hc := hd.closed n
    obtain ⟨τ, e, run⟩ := store n
    have rawCode := read _ τ hn hc e (fun θ' hθ' => by
      obtain ⟨u, k⟩ := run θ' hθ'
      -- The continuation form permits any K, even when 0 is free in θ' or τ.
      exact ⟨fun i => (u i).inst (Tronci.Term.var 0), k (.var 0)⟩)
    have e2 : E ⊙ v (d n) = v (syntaxCode (d n)) := by
      simp only [E, fn, apply_bind, eval0, eval, push, rawCode, Tronci.Machine.Tree.recode_eq]
    have h1 : Conv (Q ⬝ d n) (syntaxCode (d n)) :=
      applyQ _ _ hc (syntaxCode_closed _) e2
    exact (hconv.map (Term.app Q) (Beta.appR Q)).trans h1

  -- Krivine storage gives a proper storage operator through the quoter.
  have krivine_storage : HasKrivineStorageOperator d → HasStorageOperator d := by
    intro h
    obtain ⟨Q, hQ⟩ := krivine_quoter h
    exact ⟨_, Storage.storage_of_quoter hd.closed hQ⟩

  have storage_iff : HasStorageOperator d ↔ HasKrivineStorageOperator d :=
    ⟨HasStorageOperator.krivine, krivine_storage⟩

  have krivine_iff : HasKrivineStorageOperator d ↔ ∃ Q, IsQuoter d Q := by
    constructor
    · exact krivine_quoter
    · rintro ⟨Q, hQ⟩
      exact ⟨_, (Storage.storage_of_quoter hd.closed hQ).krivine⟩

  exact ⟨storage_iff, krivine_iff⟩
