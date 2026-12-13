import Submission.Discriminator
import Submission.Predecessor
import Submission.Quoter
import Submission.StoreTree

/-!
# Non-vacuity and sanity checks for the three storage extensions

Not imported by any `Submission.lean`, so the judge never builds it. Compile with
`bash targets/lean.sh <workspace> Submission/Checks.lean`. Each theorem instantiates an
accepted result at Nour's Church numerals (§3.1, example 1) to show that its hypotheses
are satisfiable and its conclusion is not empty.
-/

namespace Tronci.Checks
open Tronci

/-- (a) One discriminator for every injective re-enumeration of the Church numerals. -/
theorem discriminator_church : ∃ Δ, ∀ g : Nat → Nat, Function.Injective g →
    IsDiscriminator (church ∘ g) Δ := by
  obtain ⟨Δ, h⟩ := Machine.discriminatorFor (Storage.store churchSucc (church 0))
  exact ⟨Δ, fun g hg => h _ ⟨fun _ => church_normal _, fun _ => church_closed _,
    church_injective.comp hg⟩ ⟨church_storage.1, fun n => church_storage.2 (g n)⟩⟩

/-- (b) Every tail `church (a + n)` is fully adequate in the given order (Statman–Barendregt
Def. 9 via `fullAdequacy_iff_iter`). The zero test must recognise `church a`. -/
theorem fullAdequacy_church_tail (a : Nat) : ∃ S P Z, S.Closed ∧ P.Closed ∧ Z.Closed ∧
    (∀ n, Conv (iter S (church a) n) (church (a + n))) ∧
    (∀ n, Conv (P ⬝ iter S (church a) (n + 1)) (iter S (church a) n)) ∧
    Conv (Z ⬝ church a) T ∧ ∀ n, Conv (Z ⬝ iter S (church a) (n + 1)) F := by
  let d : Nat → Term := fun n => church (a + n)
  have hd : IsNormalFamily d := ⟨fun _ => church_normal _, fun _ => church_closed _,
    fun m n e => Nat.add_left_cancel (church_injective e)⟩
  have hs : IsSuccessor d churchSucc := ⟨church_successor.1, fun n => church_successor.2 (a + n)⟩
  obtain ⟨Δ, test⟩ := Machine.discriminatorFor (Storage.store churchSucc (church 0))
  have hΔ := test d hd ⟨church_storage.1, fun n => church_storage.2 (a + n)⟩
  obtain ⟨P, hp⟩ := hΔ.predecessor hd.closed hs
  exact ⟨churchSucc, P, Δ ⬝ d 0, (fullAdequacy_iff_iter (d := d) (church_closed _) churchSucc P _).mp
    ⟨hs, hp, hΔ.zeroTest (hd.closed 0)⟩⟩

/-- (c) Round trip: the trusted Church quoter gives a storage operator, which gives one new
quoter for every `church ∘ g`. No injectivity is needed in either direction. -/
theorem quoter_roundTrip : ∃ Q, ∀ g : Nat → Nat, IsQuoter (church ∘ g) Q := by
  have st : IsStorageOperator church (Storage.fromQuoter churchQuoter) :=
    Storage.storage_of_quoter church_closed church_quoter
  obtain ⟨Q, hQ⟩ := Machine.quoterFor (Storage.fromQuoter churchQuoter)
  exact ⟨Q, fun g => hQ _ (fun _ => church_normal _) (fun _ => church_closed _)
    ⟨st.1, fun n => st.2 (g n)⟩⟩

/-- (c) The stored payload is different syntax from the numeral it converts to, so quoting
it without normalising would return the wrong code… -/
theorem payload_code_differs (n : Nat) :
    ¬ Conv (syntaxCode (Storage.payload (church n))) (syntaxCode (church n)) := by
  intro h
  have e := syntaxCode_conv_iff.mp h
  simp [Storage.payload, Storage.program, church] at e

/-- …whereas normalising the reader's word and re-encoding returns the code of the numeral. -/
theorem normalize_recode (n : Nat) :
    Machine.act Machine.Tree.recode (Machine.act Machine.Tree.normalize
      (Machine.Quote.text (Storage.payload (church n)))) = Machine.v (syntaxCode (church n)) := by
  rw [Machine.Tree.normalize_eq (Storage.payload_conv (church_closed n)) (church_normal n),
    Machine.Tree.recode_eq]

end Tronci.Checks
