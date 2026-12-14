import Support.StatmanBarendregt
import Submission.Church
import Submission.TermListing

/-!
The diagonal from `sb_storage_equivalences/notes/adversarial-proofs/Checks.lean`
(`beyondNumeralSystems`). Proper storage here is directly inherited from the Church family.
-/

open Tronci Tronci.Term StatmanBarendregt

theorem sb_storage_without_enumeration :
    ∃ d : Nat → Term, IsNormalFamily d ∧ HasStorageOperator d ∧ ¬ LambdaEnumerable d := by
  classical
  obtain ⟨E, all⟩ := Term.exists_listing
  let hits (i : Nat) := ∃ k, Conv (E i ⬝ c k) (church (2 * i))
  let f (i : Nat) := if hits i then 2 * i + 1 else 2 * i
  have bound (i : Nat) : 2 * i ≤ f i ∧ f i ≤ 2 * i + 1 := by
    unfold f
    split <;> omega
  have inj : Function.Injective f := by
    intro i j e
    have := bound i
    have := bound j
    omega
  let d := church ∘ f
  obtain ⟨O, hc, store⟩ := church_hasStorageOperator
  refine ⟨d, ⟨fun _ => church_normal _, fun _ => church_closed _, church_injective.comp inj⟩,
    ⟨O, hc, fun i => store (f i)⟩, ?_⟩
  rintro ⟨a, _, into, onto⟩
  obtain ⟨i, rfl⟩ := all a
  by_cases h : hits i
  · have odd : f i = 2 * i + 1 := ite_eq_left h
    obtain ⟨k, b⟩ := h
    obtain ⟨j, e⟩ := into k
    have eq : 2 * i = f j := (church_normalFamily.conv_iff _ _).mp (b.symm.trans e)
    have ij : i = j := by have := bound j; omega
    subst j
    omega
  · obtain ⟨k, e⟩ := onto i
    exact h ⟨k, by simpa only [d, Function.comp_apply, f, ite_eq_right h] using e⟩
