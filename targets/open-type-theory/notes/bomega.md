# bomega — working notes
Status: solved (bomega_fpc_not_exists, judge ACCEPTED 2026-12-12)

## Current plan
Complete. `bash targets/judge.sh targets/open-type-theory/bomega_fpc_not_exists` returned `ACCEPTED`; the statement comparison, permitted-axiom check, Lean kernel and NanoDa kernel all succeeded. No changes to the opposite workspace or trusted inputs were needed.

## Lemmas proved (Submission/…)
In `bomega_fpc_not_exists/Submission/`, namespace `BOmega.Machine`:
- `Evaluation.lean`: finite application `Eval`, uniqueness, strict size growth and preservation of the rightmost marker, preservation of zero variable count.
- `Calls.lean`: deterministic call transitions `Move`, joinability setoid, action of offset shifts on the quotient `Run`.
- `Progress.lean`: lexicographic `Advances`, `path_progress`, `marked_separation`, `clean_separation`.
- `Model.lean`: total algebra on `Answer`, `act_B`, `act_ω`, `conv_sound` for arbitrary conversions.
- `Separation.lean`: `interp_clean`, `separate` for closed Y and any variable. The main file uses the trusted `isFixedPointCombinator_iff`.

## Informal proof

We give an algebra satisfying the two equations and separating the proposed sides. This adapts Imamura's idea of retaining the number of earlier variables in an innermost evaluation, but we keep the current call itself rather than a stream of observations. No confluence or normalization theorem about the original reduction relation is needed.

**Finite calls.** Take all syntax trees as finite values. Write `w(t)` for the number of variable leaves, `m(t)` for 1 if the rightmost leaf is a variable and 0 otherwise, and `|t|` for the node count. Define the partial application `E(f,a)` by finite derivations of these clauses:

- `E(ω,a) = E(a,a)`;
- `E(B f g,a) = E(f,E(g,a))`, requiring both inner and outer results;
- `E(f,a) = f a` (the syntax tree) for every other f.

Induction on a derivation, using disjoint cases and uniqueness of the inner result, gives uniqueness of the output. The same induction shows that if `E(f,a) = b`, then `m(b) = m(a)` and `|b| > |a|`: the last clause adds an application, and composition chains the two inequalities. Also if `w(f) = w(a) = 0` then `w(b) = 0`.

**Runs.** Use states `(f,a,k)` with a natural offset k. The following deterministic transitions follow the first unresolved subcall when an application has no finite result:

- `(ω,a,k) → (a,a,k)`;
- `(B f g,a,k) → (g,a,k+w(f))` if `E(g,a)` is undefined;
- `(B f g,a,k) → (f,b,k)` if `E(g,a) = b`.

These rules can be used on all states. Identify states if they have a common descendant by zero or more moves. This is an equivalence: two descendants of any one state are comparable by determinism, giving transitivity of joinability. A run is an equivalence class. Adding n to the offset commutes with the moves and hence induces a shift `S_n` on runs, with `S_0 = id` and `S_(m+n) = S_m ∘ S_n`.

**Algebra.** Use the disjoint union of finite values and runs. A run applied to anything returns itself. A finite f applied to a run r returns `S_w(f)(r)`. Two finite inputs f,a give `E(f,a)` if defined, otherwise the class of `(f,a,0)`. Interpret constants and variables by their syntax trees and application by this total operation.

For finite inputs, ω and B satisfy their equations by the clauses for E if all calls return. If a call fails to return, the corresponding transition identifies its run with the required subcall's run, including the shift by `w(f)` when the inner call fails to return. Partial applications of B to one and two finite inputs simply build trees. For a run r, `ω r = S_0(r) = r = r r`. In `B f g a = f (g a)`, if f is a run both sides equal f, if g is the first run both equal `S_w(f)(g)`, and if only a is a run both equal its shift by `w(f)+w(g)` since `w(B f g) = w(f)+w(g)`. This proves the equations on all inputs. Consequently each step in either application context, and hence every conversion, preserves interpretation.

**Separation.** A state with `w(f) = w(a) = 0` retains these properties and its offset along every path. Thus its run differs from its shift by one. For a state with `m(a) = 1`, the argument retains that marker. Ignoring the offset, the triple

`(|a|, m(f), −|f|)`

increases strictly in lexicographic order at each move. Duplication changes the function marker from 0 to 1. The inner move keeps the marker and shrinks the function from `B f g` to `g`; the outer move strictly increases argument size by finite growth. This excludes cycles, not infinite paths. If s and its shift by one had a common descendant t, shifting the path from s to t shows that both t and its shift are descendants of shifted s. Determinism makes them comparable. They are distinct, with identical triples, contradicting strict increase. So these runs too differ from their shifts by one.

By structural induction a closed Y denotes either a finite value p of weight zero or a run represented by a state with weight-zero function and argument. In the latter case `Y x` denotes that same run. In the former case, `Y x` denotes either a finite value b or the run from `(p,x,0)` with `m(x) = 1`. Applying the variable x on the left either gives the strictly heavier syntax tree `x b` or shifts the run by one. By separation the interpretations always differ. Taking `x = var 0` contradicts the fixed-point equation for any closed Y.

## Experiments (what, bounds, result, script)
`python3 targets/open-type-theory/notes/scratch/bomega_calls.py`: all 20,134 binary application trees over B, ω with 1–7 leaves, at most 100 application calls per phase. 8,586 normalized for both Y and Y x; 11,452 exceeded the limit for Y and 96 more for the application to x. No rank violations on recursive calls with argument ending in x, no finite witness. Timeouts are inconclusive. For the near-miss Bω(B(Bω)B) the first duplication pairs (argument count, prefix count) were (1,0), (2,0), (3,1), (4,3), (5,6), (6,10), as in Imamura §4.2.

## Dead ends (approach — why it failed)
Simply bounding the number of observable outer x's would not work: the near-miss has arbitrarily long prefixes. The proof distinguishes the remaining computations.

## Literature
- [TLCA #4](http://tlca.di.unito.it/opltlca/opltlcasu11.html), Smullyan, Statman. The older negative result concerns reduction, not conversion.
- Takuma Imamura, [Bluebirds and mockingbirds cannot produce a fixed-point combinator](https://arxiv.org/html/2609.21765v2), arXiv:2609.21765v2, §§2–3 (Theorem 8 and Corollary 14). Found via web search. The catalogue appears out of date. The paper uses tail equivalence of leftmost-innermost duplication traces; it also allows I. We only need B and ω here.
- TheoremSearch (both, cs.LO) returned Endrullis–Hendriks–Klop, [arXiv:1002.2578](https://arxiv.org/abs/1002.2578), on clocked Böhm trees; not used in this proof.

## Definition issues
Reviewed `Challenge.lean` and `Support/BOmega.lean`: `Term` is precisely the finite applicative syntax with variables and B, ω, and `Closed` excludes all variable leaves. `Step` contains both intended rules and both context closures; `Conv` is its equivalence closure, not just forward reduction. The quantifier in `IsFixedPointCombinator` includes the free variable `var 0`; the trusted substitution lemma proves this test equivalent for a closed Y. The proof does not rely on a vacuous hypothesis, evaluation-strategy restriction on conversion, or a definition error. It excludes uniform selection, not individual fixed points such as `ω (B x ω)`. The open-status comments are historical, not part of the definitions.

## Log (one line per round: date, what was tried, outcome)
- 2026-12-12: Found Imamura's negative result, tested call ranks, formalized a call-state variant for B and ω. Judge ACCEPTED bomega_fpc_not_exists; rechecked the trusted definitions and recorded the argument above.
