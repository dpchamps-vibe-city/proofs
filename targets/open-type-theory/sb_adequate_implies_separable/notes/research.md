# sb_adequate_implies_separable — working notes

Status: solved (`sb_adequate_implies_separable`, judge ACCEPTED 2026-12-13)

## Current plan (done)

Paper Theorem 20 (i) ⇒ (v), equation (1): from the adequate system's iterates
`e k = Sⁿ O` build a fixed-point counter `H = Y (λh x. (Z x) (c 0) (cSuc (h (P x))))`
with `H (e k) =β c k` for all `k`.  Then map each `dₙ` to the iterate index of its
class (`Classical.choose`). The label is injective because equal labels give the same
β-class, and the classes of `dₙ` are distinct (`IsNormalFamily.conv_iff`).
Separately, `index_unique` shows each class has a unique iterate index.

## Lemmas proved (Submission/CountDown.lean, namespace SbCounter)

- `aSuc_closed`, `aSuc_conv k : Conv (aSuc ⬝ c k) (c (k+1))` — Church successor
  on the paper's step-first numerals, via `c_iter`.
- `yComb_closed`, `yFixed M : Conv (yComb ⬝ M) (M ⬝ (yComb ⬝ M))` — two β steps
  of the double redex; the inner renaming is removed by `Term.inst_shift` /
  `Term.subst_rename` + `Term.subst_id`.
- `core P Z` / `counter P Z`, `core_closed`, `counter_closed`.
- `run` — two-step β-unfolding of `(core P Z ⬝ H) ⬝ x` for closed `H, P, Z`.
- `ite_true`, `ite_false` — Church booleans select a branch by application even
  when only β-convertible to `T`/`F`.
- `underLeftApp` — congruence under two trailing arguments.
- `counter_conv` — the induction proving `Conv (counter P Z ⬝ e k) (c k)` for any
  `e` with `IsPredecessor e P` and `IsZeroTest e Z`.

Submission.lean: the final theorem, using only `Classical.choice` for the index
of each class.

## Experiments (what, bounds, result, script)

- Informal β-reduction traces of `Y M` and of the counter at small `k` checked
  the de Bruijn bookkeeping. The judged proof treats all `k` by induction.
- Coverage (from `betaRange` equality), predecessor and zero test are the
  parts of Def. 9 used by the construction.

## Dead ends

- Treating the input `e k` as a Church iterator is not justified by the
  adequacy witnesses. The fixed-point counter instead uses the supplied
  predecessor and zero test.
- Using `∃!`/`ExistsUnique` for the class index requires an import the trusted
  files do not provide; keeping a plain `∃` witness and proving injectivity from
  the distinctness lemmas avoids the import entirely and needs no uniqueness.

## Literature

- R. Statman, H. Barendregt, *Böhm's Theorem, Church's Delta, Numeral Systems,
  and Ershov Morphisms* (2005) — Theorem 20, equation (1).
- H. Barendregt, *The Lambda Calculus* (1984), Lemma 6.4.5.

## Definition issues

None.  `HasAdequateEnumeration` and `Separable` are exactly the paper's Defs. 9
and 6 on representatives; `index_unique` shows the adequacy witnesses force the
iterate classes to be distinct modulo β, so the two premises of the theorem are
not degenerate.

## Log

- 2026-12-13: built `Submission/CountDown.lean` (Y combinator, counter, induction)
  and `Submission.lean`; compiled clean with `targets/lean.sh`; judge ACCEPTED by
  both Lean and NanoDa with the pinned digest.
