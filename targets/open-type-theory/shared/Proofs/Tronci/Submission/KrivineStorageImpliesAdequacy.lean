import Support.TronciKrivine
import Submission.Equality
import Submission.KReader

/-!
Tronci's conjecture for Krivine storage in the pure λ-calculus. A closed operator
returning instances of a fixed (possibly open) template per numeral gives a closed predecessor.
See Nour (1997), §3.1, remark and conjecture (arXiv:0905.0574), and *On Storage Operators*,
§§3–4 (arXiv:0905.1099). The accepted proper-storage proof requires closed representatives.

Opposite: `tronci_krivine_counterexample`. Calibration: `tronci_krivine_of_proper`.
-/

open Tronci Tronci.Machine

theorem tronci_krivine_storage_implies_adequacy :
    ∀ d : Nat → Term, IsNumeralSystem d → HasKrivineStorageOperator d → IsAdequate d := by
  intro d hd h
  obtain ⟨O,hO⟩ := h
  obtain ⟨co,store⟩ := (isKrivineStorageOperator_iff d O).mp hO
  obtain ⟨Q,read⟩ := Machine.KRead.reader O co
  have code (n : Nat) : Q ⊙ Machine.v (d n) = Machine.Quote.text (d n) := by
    obtain ⟨τ,e,run⟩ := store n
    apply read _ τ (hd.normal n) (hd.closed n) e
    intro θ hθ
    obtain ⟨_,k⟩ := run θ hθ
    exact ⟨_,k (.var 0)⟩
  obtain ⟨Δ,test⟩ := Machine.KRead.discriminator hd Q code
  obtain ⟨_,hs⟩ := hd.successor
  exact Machine.search test hd.closed hs
