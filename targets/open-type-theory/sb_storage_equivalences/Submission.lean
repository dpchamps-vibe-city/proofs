import Support.StatmanBarendregt
import Submission.KReader
import Submission.StoreTree
import Submission.Recode

/-!
OPEN as a project extension of `tronci_storage_iff_quotation` and
`tronci_krivine_storage_implies_adequacy`, not a literature problem. Compare existence,
not equality of the operators (Nour 1997 §3.1; *On Storage Operators* §§3–5). No successor,
zero test or enumeration. The quoter returns the code of the normal form even on open inputs.

Proof: proper storage includes Krivine storage (Support.TronciKrivine). A Krivine operator
yields a uniform quotation (the KRead reader, then re-encode the reader's tree as the fixed
syntax code), which yields a proper storage operator by the accepted quotation⇒storage
construction. Proper storage implies Krivine storage, so the two existences agree.
The second conjunct follows because quotation implies proper storage (same construction),
which again includes Krivine storage.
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
    obtain ⟨Q₀, read⟩ := Machine.KRead.reader O co
    let E := fn 1 (val Tronci.Machine.Tree.recode ◇ (val Q₀ ◇ arg 0))
    obtain ⟨Q, closed, applyQ⟩ := close₁ E
    refine ⟨Q, closed, fun n θ hconv => ?_⟩
    have hn := hd.normal n
    have hc := hd.closed n
    obtain ⟨τ, e, run⟩ := store n
    have rawCode := read _ τ hn hc e (fun θ' hθ' => by
      obtain ⟨u, k⟩ := run θ' hθ'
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
