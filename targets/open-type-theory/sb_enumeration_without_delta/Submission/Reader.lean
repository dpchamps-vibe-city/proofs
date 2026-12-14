import Submission.MeterReplay
import Submission.MeterSim

/-!
# Reading the payload of a storage operator

The two-trace reader from `tronci_storage_implies_discriminator`, before
comparison of the payloads. It depends on `O` alone.
-/

namespace Tronci.Machine
open Term Queries Window Expr

/-- Read the syntax of the fixed payload `u`, not necessarily the normal form `t`.
The two traces are the only uses of the storage specification. -/
theorem Meter.reader (O : Term) : ∃ Q : V, O.Closed → ∀ t u : Term,
    t.Normal → t.Closed → u.Closed → Conv u t →
    HeadRed (initial O t) (var 0 ⬝ u) → HeadRed (O ⬝ u ⬝ var 0) (var 0 ⬝ u) →
    Q ⊙ v t = Quote.text u := by
  obtain ⟨F, loadF⟩ := Meter.load O
  obtain ⟨W, width⟩ := Meter.search F
  obtain ⟨R, read⟩ := Family.extractor O
  refine ⟨fn 1 (val R ◇ (val W ◇ arg 0) ◇ arg 0), ?_⟩
  intro co t u nt ct cu conv first second
  obtain ⟨_, run⟩ := Run.of_steps (steps_of_head second)
  obtain ⟨p, bound, least⟩ := Meter.peak run
  have start := Meter.bound_first nt cu conv bound
  obtain ⟨w, le, eq⟩ := width _ p (Meter.two co loadF ct cu first start second bound least)
  have fit := scope_fit nt (Meter.observed start le first)
  simp only [fn, apply_bind, eval0, eval, push, eq, read w _ (count_church w)]
  exact extract_scoped co ct fit cu first .refl

end Tronci.Machine
