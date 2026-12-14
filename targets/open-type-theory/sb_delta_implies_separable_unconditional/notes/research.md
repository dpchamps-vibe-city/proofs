# sb_delta_implies_separable_unconditional — working notes

Status: counterexample in the [opposite workspace](../../sb_delta_without_separation/README.md). This workspace retains the original starter for the false direction.

## Reduction

The positive statement would yield `P` with `SBHandshake.Paints P`. On arbitrary closed normal M,N with `M N =β T`, P must give a Church number. If also `M' N' =β T` but both crossed applications give F, the two numbers must differ. No other pairwise constraint. This is *necessary* by `SBHandshake.characterization` in the negative workspace, not just a speculative strengthening. The discriminator has disappeared, and the only reference computation is applying one raw normal form to another.

## Lemmas proved (Submission/…)

In the opposite workspace, [Handshake.lean](../../sb_delta_without_separation/Submission/Handshake.lean): `shell_closed`, `shell_normal`, `separate`. For a possibly nonnormalizable Δ write `S I =β Δ` with S normal, by abstracting a fresh variable inserted at each application. Then `M(x) = λq.q (λy i.i S i x y)`, `N(y) = λk.k y I` are normal for normal inputs, with `M(x) N(y) =β Δ x y`. Compose P with these two functions. The converse from diagonalization and the impossibility of P are proved in [HandshakeDiagonal.lean](../../sb_delta_without_separation/Submission/HandshakeDiagonal.lean) and [Unpaintable.lean](../../sb_delta_without_separation/Submission/Unpaintable.lean).

## Experiments

See the joint research log. The two-colour obstruction is tested on a finite sample of the graph in the other workspace.

## Dead ends / cautions

* Δ on an arbitrary normal form outside the family need not return a boolean, so an exhaustive syntax search using Δ directly is unjustified. No parallel-or.
* The storage meter bounds heights by instrumenting *every push of a clean second computation*. In `M N =β T` both pieces are raw; the result supplies neither's syntax. Replacing a slot at entry to N is not the same as instrumenting each push. If a slot at height w was never the first padding cell one cannot conclude that all entry heights were below w; even if that cell was hit, it may have been on a later call with smaller height. A proposed width-bounding trial needs an argument for these cases.

## Literature

[Statman–Barendregt (2005)](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt) Def. 6 and Thm. 20; [catalogue](../../CATALOGUE.md#statmanbarendregt-with-storage) on Gaborovič (1995), where the labelled paths require more uniformity. See joint notes for TheoremSearch and internal references.

## Definition issues

None identified. The construction uses step-first c and never assumes that the label is the input index.

## Log

* 2026-12-14 UTC: first round. Factored arbitrary discriminators through pairs of normal forms and reduced the goal to uniform colouring; see [joint notes](../../sb_delta_without_separation/notes/research.md) for the converse reduction, the counterexample and parallel tests.
