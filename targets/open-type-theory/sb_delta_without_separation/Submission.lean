import Support.StatmanBarendregt
import Submission.HandshakeDiagonal
import Submission.Unpaintable

/-!
# Church's delta without a separator

A separator for the diagonal family would label the endpoints selected
against it. At a shared tag the discriminator still separates the endpoints:
the lock of either accepts its own key and rejects the other one.
-/
open Tronci StatmanBarendregt

theorem sb_delta_without_separation :
    ∃ d : Nat → Term, IsNormalFamily d ∧ (∃ Δ, IsDiscriminator d Δ) ∧ ¬ Separable d :=
  SBHandshake.diagonal SBInterlock.impossible
