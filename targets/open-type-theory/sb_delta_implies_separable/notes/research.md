# sb_delta_implies_separable — working notes
Status: solved (judge ACCEPTED 2026-12-13)

## Result
Proved Theorem 20 (iii) ⇒ (v) of Statman–Barendregt (2005) in Lean for normal families:
`IsNormalFamily d → LambdaEnumerable d → (∃ Δ, IsDiscriminator d Δ) → Separable d`.
Implemented the first-hit μ-search with the λ-enumeration directly (no Ershov morphisms),
repeating allowed.

## Construction (Submission/FirstHit.lean)
- Terms: `B` (boolean select), `cs` (successor on `c`), `θ` (Turing fixed point),
  `G h m y = B (Δ (E y) m) y (h m (cs y))`, `H = θ G`, `D = λm. H m (c 0)`.
- σ = class map of the enumeration; kstar n = first k with σ k = n (Nat.find, classical).
- `E ⬝ c (kstar n) =β d n`; `D (d n) =β c (kstar n)`; kstar injective.
- Reusable exported theorem `FirstHit.firstHit` keeps the enumeration witness.

## Experiments
- Ordered the λ-calculus `Conv`-lemmas (B_T/B_F via `B_app`; `cs_succ` via `c_iter`;
  `θ_self` as two root β-steps; `G_step`/`H_unfold` by one fold of the fixed point).
- The search lemma is a descending induction on `kstar n - j` → proved instead by upward
  induction on `j` with index `kstar n - j`.

## Dead ends
- No uniform bound on the first matching index is supplied by the hypotheses.
  The construction uses Turing's `θ` rather than a search with a fixed cutoff.
- `Nat.find` needs `Mathlib.Data.Nat.Find` (not transitively imported by `Support`).
- The two arithmetic goals for the descending search proof use `Nat.sub_*` lemmas.

## Definition issues
None found. On the β-closure among closed terms of a normal family,
`isDiscriminator_iff` and `isSeparator_iff` recover Defs. 17(iii) and 6.
`isEnumerator_iff` recovers the λ-term side of Lemma 11; neither the RE side nor
families without normal representatives are needed for this calibration.

## Log
- 2026-12-13: built FirstHit.lean + Submission.lean; judge ACCEPTED after local lean.sh checks.
