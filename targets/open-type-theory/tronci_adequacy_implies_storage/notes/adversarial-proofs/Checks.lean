import Submission
import Support.StatmanBarendregt

/-! Review probes, not part of the judged import graph. -/

namespace AdequacyStorageReview
open Tronci Tronci.Term StatmanBarendregt

#print axioms tronci_adequacy_implies_storage
#print axioms Storage.of_predecessor
#print axioms Storage.store_run
#print axioms Queries.StdRed.of_conv
#print axioms isStorageOperator_iff

/-- A nonvacuity check from the independent Church predecessor in the trusted library. -/
theorem adequate_exists : ∃ d : Nat → Term, IsNumeralSystem d ∧ IsAdequate d := by
  obtain ⟨p, _, hs, ha⟩ := (hasAdequateEnumeration_iff church_normalFamily).mp church_adequate
  exact ⟨church ∘ p, hs, ha⟩

/-- The input is genuinely open and shares its free index with the continuation. -/
def openOne : Term := lam (church 1) ⬝ var 0

theorem openOne_conv : Conv openOne (church 1) := by
  simpa only [openOne, inst, (church_closed 1).subst] using
    (Beta.root (church 1) (var 0)).conv

/-- Attack the reader directly, without using adequacy-implies-storage: it must
stop at a nonnormal payload, not at a normal form or an input-dependent expansion. -/
theorem literal_payload : ¬ openOne.Fresh 0 ∧ ¬ (iter churchSucc (church 0) 1).Normal ∧
    HeadRed (Storage.store churchSucc (church 0) ⬝ openOne ⬝ var 0)
      (var 0 ⬝ iter churchSucc (church 0) 1) := by
  refine ⟨fun h => h.2 rfl, ?_, Storage.store_run church_successor.1 (church_closed 0) openOne_conv _⟩
  intro hn
  exact hn _ (.root _ _)

#print axioms adequate_exists
#print axioms literal_payload

end AdequacyStorageReview
