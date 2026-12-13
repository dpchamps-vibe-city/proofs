# sb_delta_implies_storage — working notes

Status: solved (judge ACCEPTED 2026-12-13, digest 744159e301…528525 via
`targets/judge.sh --expect`, Lean default + NanoDa + axiom + statement checks).

## Current plan (final)

The theorem is proved by composing two statements:

1. `FirstHit.firstHit` (`Submission/FirstHit.lean`) — closed first-hit μ-search:
   `∃ D label, D.Closed ∧ (∀ n, Conv (D ⬝ d n) (c (label n))) ∧ (∀ n, Conv (E ⬝ c (label n)) (d n))`.
   Shared with the [delta-to-separability proof](../../sb_delta_implies_separable/README.md);
   both use the same canonical first-hit module.
2. `storage_from_firstHit` (`Submission/StorageBridge.lean`) — the storage bridge built
   in this lane: from `D, label` to `HasStorageOperator d`, by feeding the trusted
   proper Church storage operator `Krivine.churchStore_expands_proper` with
   `flipArgs (D θ)` and continuation `λu. K (E (flipArgs u))`.

## Lemmas proved (Submission/StorageBridge.lean)

- `Bridge` operator term; `Bridge_closed`.
- `bridge_eq1/2/3` — the three de Bruijn substitution equalities behind the head steps;
  assembled into `bridge_steps : HeadRed (Bridge O D E ⬝ θ ⬝ K) (O ⬝ (flipArgs ⬝ (D ⬝ θ)) ⬝ (lam (K.rename succ ⬝ (E ⬝ (flipArgs ⬝ var 0)))))`
  for closed `O, D, E` and arbitrary `θ, K`.
- `storage_from_firstHit` — the whole bridge: chosen representative
  `τ := E ⬝ (flipArgs ⬝ uₖ)` (closed, `=β d n`), and for every `θ =β d n` and every
  continuation `K` the head-reduction `Bridge ⬝ θ ⬝ K ⇒ K ⬝ τ`. Consumes
  `isStorageOperator_iff` (`.mp` on the Church side, `.mpr` on the new operator), so the
  definitional fresh-variable form comes out without any freshness bookkeeping.

`FirstHit.lean` additionally proves the search program as such: `B_T`, `B_F`, `cs_succ`,
`θ_self`, `G_step`, `H_unfold`, `firstHit`.

## Experiments

- A separate scratch indexer worked on the shared library's `church k` numerals,
  with `flipArgs` for the output. Its final indexer theorem was incomplete; it was
  dropped in favor of the accepted `FirstHit`, which searches on the paper's `c k`.

## Dead ends (approach — why it failed)

- Y-combinator conversion lemma (Curry `Y`): completed; not a dead end, but the
  sibling's Turing `θ` is shorter to use.
- `searchF_closed` `omega` failure: residual goals were `(var i).Fresh (k)`; fixing by
  giving `simp` the exact closedness instances (`hΔ (f+3)` etc.) + `omega` solved it.
- `SpineStep.root` elaboration: goals with an unsimplified `inst` RHS must be stated
  first with the raw `inst` and then rewritten with `change`+`rw` (pattern of
  `church_headRed`), rather than closed in one `refine`. This stabilized `bridge_steps`.

## Definition issues

None found. The bridge uses head reduction through the trusted Church storage
operator. The payload is selected before quantifying over the presentation and
continuation; only conversion of the input to a Church numeral is used to apply the
Church store. The existing `not_storage_passThrough` distinguishes this conclusion
from mere conversion.

## Literature

- Statman & Barendregt 2005, Lemma 11 and equation (5) in Theorem 20's proof: first-hit μ-search.
- Nour 1997 §3.1, Theorem 8 and proper storage definition; *On Storage Operators* §§3–5
  (proper vs. Krivine). The trusted `Support.TronciKrivine` already proves proper for
  Church numerals and exhibits the proper operator used here.

## Log

- 2026-12-13: assembled plan from the parent's bridge design (isStorageOperator_iff
  continuation form; enumerate first-hit indexer); built storage bridge, then a
  self-contained indexer; later replaced the indexer with the shared accepted
  `FirstHit` artifact; final `Submission.lean` judged ACCEPTED.
