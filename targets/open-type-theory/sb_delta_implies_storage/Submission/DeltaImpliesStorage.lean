import Support.StatmanBarendregt
import Submission.FirstHit
import Submission.StorageBridge

/-!
Project extension: with a λ-enumerator and Church discriminator, obtain proper storage
in Nour's sense (1997, §3.1). The first-hit search follows Statman–Barendregt (2005),
Lemma 11 and Theorem 20, equation (5). No operations on the
given indices are supplied. A single closed operator must work even on open presentations.

Converse: `tronci_storage_implies_discriminator`. Boundary: `sb_delta_without_storage`.

Our route, one statement at a time:
1. `FirstHit.firstHit` turns the discriminator `Δ` and λ-enumerator `E` into a closed
   first-hit indexer `D` with `D ⬝ d n ≃β c (label n)` and `E ⬝ c (label n) ≃β d n`.
2. `storage_from_firstHit` builds the proper storage operator
   `λθ K. O (flipArgs (D θ)) (λu. K (E (flipArgs u)))` from the *trusted* proper Church
   operator `Krivine.churchStore_expands_proper`, the enumerator and the indexer. The
   output `τ` is `E (flipArgs uₙ)` for the fixed closed Church representative `uₙ`, so it
   is closed, β-convertible to `d n`, and reached by genuine head reduction from *every*
   presentation `θ ≃β d n` (the arbitrary-continuation form `isStorageOperator_iff`
   handles open `θ` and `K` without any freshness bookkeeping).
-/

open Tronci StatmanBarendregt

theorem sb_delta_implies_storage :
    ∀ d : Nat → Term, IsNormalFamily d → LambdaEnumerable d →
      (∃ Δ, IsDiscriminator d Δ) → HasStorageOperator d := by
  intro d hd hen hδ
  obtain ⟨Δ, hΔ⟩ := hδ
  obtain ⟨E, hE⟩ := hen
  obtain ⟨D, label, hD, hRep, hLbl⟩ := FirstHit.firstHit d hd (E := E) hE (Δ := Δ) hΔ
  exact storage_from_firstHit d (D := D) (E := E) (label := label)
    hE.1 hD hRep hLbl
