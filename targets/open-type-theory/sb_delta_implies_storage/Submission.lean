import Support.StatmanBarendregt

/-!
OPEN as a project extension: add proper storage (Nour 1997, §3.1, Theorem 8) to
Statman–Barendregt (2005), Lemma 11 and Theorem 20 (iii) ⇒ (i). No operations on the
given indices are supplied. A single closed operator must work even on open presentations.

Converse: `tronci_storage_implies_discriminator`. Boundary: `sb_delta_without_storage`.
-/

open Tronci StatmanBarendregt

theorem sb_delta_implies_storage :
    ∀ d : Nat → Term, IsNormalFamily d → LambdaEnumerable d →
      (∃ Δ, IsDiscriminator d Δ) → HasStorageOperator d := by
  sorry
