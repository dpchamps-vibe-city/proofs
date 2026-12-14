import Submission

/-! Negative and positive controls for calling a program an enumerator. -/

namespace StorageEnumerationReview
open Tronci Tronci.Term StatmanBarendregt

#print axioms sb_storage_without_enumeration
#print axioms Tronci.Term.exists_listing
#print axioms Tronci.church_hasStorageOperator
#print axioms StatmanBarendregt.isEnumerator_iff

/-- Try using the ambient Church enumerator for a subfamily. Precisely the omitted
classes give junk outputs, not a different admissible order. This does not use the
judged witness or show anything about other candidate programs. -/
theorem ambient_enumerator_iff (f : Nat → Nat) :
    IsEnumerator (church ∘ f) flipArgs ↔ Function.Surjective f := by
  constructor
  · intro h k
    obtain ⟨i, e⟩ := h.2.1 k
    exact ⟨i, (church_normalFamily.conv_iff _ _).mp (e.symm.trans (flip_c k))⟩
  · intro h
    refine ⟨flipArgs_closed, ?_, fun i => ⟨f i, flip_c (f i)⟩⟩
    intro k
    obtain ⟨i, rfl⟩ := h k
    exact ⟨i, flip_c (f i)⟩

/-- Positive control: an actual proper subfamily can still have a *different* enumerator.
Deleting Church zero alone does not yield the witness. -/
theorem tail_enumerable : LambdaEnumerable (fun n => church (n + 1)) := by
  let E := lam (churchSucc ⬝ (flipArgs ⬝ var 0))
  have he : E.Closed := fun i => ⟨church_successor.1 _, flipArgs_closed _, Nat.zero_ne_add_one _⟩
  have run (n : Nat) : Conv (E ⬝ c n) (church (n + 1)) := by
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, church_successor.1.subst, flipArgs_closed.subst]
    exact ((flip_c n).map (app churchSucc) (Beta.appR _)).trans (church_successor.2 n)
  exact ⟨E, he, (fun n => ⟨n, run n⟩), fun n => ⟨n, run n⟩⟩

#print axioms ambient_enumerator_iff
#print axioms tail_enumerable

end StorageEnumerationReview
