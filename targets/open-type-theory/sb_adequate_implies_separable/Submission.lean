import Submission.CountDown

/-!
KNOWN calibration: Statman–Barendregt (2005), Theorem 20 (i) ⇒ (v).  Count back to zero
in the order supplied by Def. 9 (equation (1) of the proof).  `HasAdequateEnumeration`
supplies closed `O, S, Z, P` with `{iter S O}ᵝ = betaRange d`, `P` a predecessor and `Z`
a zero test on the iterates.  `SbCounter.counter_conv` proves equation (1) for these
iterates: the fixed-point counter `H = Y (λh x. (Z x) (c 0) (cSuc (h (P x))))` returns
the Church numeral `c k` on `iter S O k`.  Since the iterates are distinct modulo β
(`index_unique`), the classes of `d` are in bijection with the iterate indices via the
chosen `k` with `Conv (d n) (iter S O k)`, giving the injective Church label of a
separator.
-/

open Tronci StatmanBarendregt

theorem sb_adequate_implies_separable :
    ∀ d : Nat → Term, IsNormalFamily d → HasAdequateEnumeration d → Separable d := by
  intro d hd h
  rcases h with ⟨O, S, Z, P, ho, hs, eq, hp, hz⟩
  let e : Nat → Term := iter S O
  let H : Term := SbCounter.counter P Z
  have hH : H.Closed := by simpa [H] using SbCounter.counter_closed hp.1 hz.1
  have cnt (k : Nat) : Conv (H ⬝ e k) (c k) := by
    simpa [H] using SbCounter.counter_conv hp hz k
  have uni (n : Nat) : ∃ k : Nat, Conv (d n) (e k) := by
    have mem : betaRange d (d n) := ⟨hd.closed n, n, .refl _⟩
    rw [eq] at mem
    simpa [e] using mem.2
  let kOf : Nat → Nat := fun n => Classical.choose (uni n)
  have kspec (n : Nat) : Conv (d n) (e (kOf n)) := (Classical.choose_spec (uni n))
  refine ⟨H, hH, kOf, ?_inj, ?_out⟩
  · intro m n hmn
    have ce : Conv (d m) (d n) := (kspec m).trans (by
      rw [hmn]
      exact (kspec n).symm)
    exact (hd.conv_iff m n).mp ce
  · intro n
    have step : Conv (H ⬝ d n) (H ⬝ e (kOf n)) :=
      (kspec n).map (fun t => H ⬝ t) (fun b => Beta.appR H b)
    exact step.trans (cnt (kOf n))
