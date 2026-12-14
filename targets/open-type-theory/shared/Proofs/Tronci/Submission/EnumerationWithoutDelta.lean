import Submission.DeltaImpliesStorage
import Submission.NonadequateNumeralSystem
import Submission.StorageImpliesAdequacy

/-! Numeral-system enumeration does not provide a Church discriminator. -/

open Tronci Tronci.Term StatmanBarendregt

/-- The step-first Church iterator enumerates the given order from a successor and `d₀`.
No predecessor or zero test is used. -/
theorem Tronci.IsNumeralSystem.lambdaEnumerable {d : Nat → Term} (hd : IsNumeralSystem d) :
    LambdaEnumerable d := by
  obtain ⟨S, hs⟩ := hd.successor
  let E := lam (var 0 ⬝ S ⬝ d 0)
  have run (k : Nat) : Conv (E ⬝ c k) (d k) := by
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, hs.1.subst, (hd.closed 0).subst]
    exact (c_iter k S (d 0)).trans (hs.iter (hd.closed 0) k).2
  exact ⟨E, fun i => ⟨⟨Nat.zero_ne_add_one i, hs.1 (i + 1)⟩, hd.closed 0 (i + 1)⟩,
    fun k => ⟨k, run k⟩, fun k => ⟨k, run k⟩⟩

theorem sb_enumeration_without_delta :
    ∃ d : Nat → Term, IsNumeralSystem d ∧ LambdaEnumerable d ∧ ¬ (∃ Δ, IsDiscriminator d Δ) := by
  obtain ⟨d, hd, hn⟩ := tronci_nonadequate_numeral_system
  have he := hd.lambdaEnumerable
  refine ⟨d, hd, he, fun hδ => hn ?_⟩
  exact tronci_storage_implies_adequacy d hd (sb_delta_implies_storage d hd.normalFamily he hδ)
