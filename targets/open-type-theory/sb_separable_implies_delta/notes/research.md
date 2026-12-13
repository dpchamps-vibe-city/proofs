# sb_separable_implies_delta — working notes

Status: solved (calibration, judge ACCEPTED 2026-12-13).

## Current plan

Proved `∀ d, IsNormalFamily d → Separable d → ∃ Δ, IsDiscriminator d Δ` by composing
the separator `D` with a Church-numeral equality test `eqNum` built from the
predecessor `P` (iterated by the other numeral) and the zero test `cZ`.

## Lemmas proved (Submission/Delta.lean, namespace `SBDelta`)

- `descendI t` : `(G t) I =β t f` — handing the projector to a pair resumes the countdown.
- `descendF t` : `(G t) f =β f (t f)` — driving a pair with the function argument.
- `applyVar k` : `iter G K k f =β f^k z` under `λf.λz` (the iterate counts up).
- `combo k` : `iter G K k I =β f^{pred k} z` under `λf.λz` (projecting gives the predecessor).
- `cPred_conv n` : `P (c n) =β c (Nat.pred n)`, `P := λn.λf.λz. n G K I`.
- `monus a b` : `iter P (c a) b =β c (a - b)` (truncated difference).
- `cZ_conv n` : `cZ (c n) =β (if n = 0 then T else F)`.
- `leNum_conv a b` : `cZ (b P a) =β (if a ≤ b then T else F)`.
- `eqNum_conv a b` : `eqNum (c a) (c b) =β (if a = b then T else F)`.
- `boolTrue`/`boolFalse` : Church-boolean selection.

## Experiments

None needed beyond compile-checked steps of the two reduction chains.  `probe` files
(leftover from the prior worker: `Submission/EqSpec.lean`, `Submission/Scratch.lean`)
did **not** compile (the first `predTerm` example's proof had the wrong map-congruence
orientation and an unproven last β step; the second had a `sorry`) and were removed;
the predecessor body itself was kept (it is the same `n (λg h. h (g f)) (λu.z) (λu.u)`
construction), re-proved from scratch.

## Dead ends

- Wrapping the two-order-test conjunction as a nested lambda where the `change` had to
  see `Nat.pred (k+1)` folded; solved by `cases k` + `rw [Nat.pred_succ]`.
- `simpa` normalization battles: `def`s/abbrevs are only unfolded when named in the
  simp set.  The disciplined fix is to list every involved name
  (`cZ, cPred, cG, cK, cI, T, F, Term.inst/subst/up/single/rename, ...`) in each
  `simpa`, or to let `change` reduce `iter`/`Nat` at kernel transparency.

## Literature

- Statman & Barendregt 2005, Theorem 20 (v) ⇒ (iii); the proof of (v) ⇒ (i)
  compares labels on Church numerals, which is exactly the comparison used here.

## Definition issues

None found within the stated normal-family scope. `isSeparator_iff` and
`discriminator_iff` identify the indexed predicates with Defs. 6 and 17(iii) on
β-closure among closed terms. The predecessor construction uses the paper's
step-first `c`; it does not require λ-enumerability.

## Log

- 2026-12-13: inherited scratch with two non-compiling probes.  Rebuilt the whole
  development in `Submission/Delta.lean`; judge accepted (report.json: Lean default +
  nanoda kernels success; statements + axioms success).
