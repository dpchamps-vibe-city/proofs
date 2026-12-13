# Informal proof: storage implies adequacy

[Overview](../README.md) · [Recursive first-hit replay](recursive-first-hit-replay.md) · [Lean module guide](modules.md) · [Research history](research.md) · [Experiments](experiments.md)

The [submission](../Submission.lean) for Nour §3.1 in the pure λ-calculus was accepted by the pinned judge on 2026-12-13 UTC (Lean default and NanoDa; see [verification details](../second-independent-review.md#2-independent-verification)).

Assume a system of distinct closed β-normal numerals `dₙ` with closed successor and zero test. [Storage](../../shared/Support/Tronci.lean#L164) supplies one closed operator `O` and, for each `n`, a closed `u =β dₙ` independent of the presentation given to `O`.

**Claim.** Given the closed storage operator O, one can λ-define equality on the numerals. This implies adequacy by searching the successor orbit. The proof works with β alone. Below an equation between programs means β-convertibility, not literal identity. In contrast the two storage traces and their outputs are on syntax modulo α. All stack notation `x L` means application of x to the members of L in order, with the top of the stack first. The unknown numeral is supplied as a λ-term, **not** as syntax.

## 1. Two finite traces and the bound we need

Fix t = dₙ. Let u be its closed stored representative, not necessarily normal. For the proof only, paint t by wrapping every node, variables included, in a vacuous redex `(λz.node) m`, with fresh m. Use capture-avoiding substitution, keeping the tags on the original variable occurrences *around* the substituted values. The resulting `t*` is β-convertible to t. With f distinct from m, storage gives the traces

```
A: O t* f  ≻  f u                    B: O u f  ≻  f u.
```

Neither trace can enter a leading λ because it would stay under a λ and could not end at `f u`. Thus these are spine contractions. Define height by `h(a b)=h(a)+1`, zero on λ and variable. Let p be the maximum height on B, including endpoints. This bounds every spine-reachable state, by determinism and the absence of a further step at `f u`.

Every state on A has height at most p+1. To see this, weak-head factorization of reduction to a normal form gives a tree of reductions from u to t: expose each root constructor by spine steps, then give such trees for its immediate subterms. This follows by Church–Rosser and the factorization proved in [Standard.lean](../Submission/Standard.lean).

Relate terms by matching variables, λs and applications, with an extra clause relating a painted subtree to any term admitting such a tree to the unpainted subtree, in related environments. This relation is stable under β-instantiation away from the tag variable. A spine step on the left matches zero or more on the right: a tag removal uses precisely the exposing steps for the corresponding constructor; an ordinary β-step matches by instantiation. A painted box has height one, so by induction on the relation the left height exceeds the right by at most one. See [Queries.Sim](../Submission/Paint.lean) and [Meter.bound_first](../Submission/Meter.lean#L57).

In particular when a painted variable-headed spine with r children is used, removing its application tags and the variable tag exposes all r children on the pending stack, so r ≤ p+1. Nothing is required of unvisited spines.

## 2. A bounded stack reader

[Window.run](../Submission/Window.lean#L94) uses `I = λx.x`. Write a triple as a function on three-way selectors and represent lists by Scott nil/cons. For every w construct a selector S(a) and a fixed list Pad such that

```
S(a) L Pad = ⟨a, list(L), I⟩
```

whenever all entries of L after the first w+1 are themselves selectors S(b). In particular the first w+1 entries are arbitrary and need not terminate. This also works for the empty list.

Here is the construction, suppressing the subscript w. Let Trail be w copies of I followed by D. Set `D Q Trail = (first Q) third`, `E Q Trail = second Q` by ignoring w+1 arguments. Let `Pad = S(I)^(w+1), E` (repetition as arguments). Define `S(a) = slide (λl.⟨a,l,I⟩)` with a fixed point satisfying, for a block Y of length w,

```
slide k x Y z = z ⟨x, k nil, slide (λl.k (cons x l)) Y z⟩ Trail.
```

Consequently `slide k Q Trail = Q third` by the D rule. When z is any S(b), the slide equation therefore advances one place, accumulating x and restoring Y,z. As long as any of L remains, z has index w+1 in the current suffix, so it is a selector, either from L or padding. When only Pad remains, z is E and we obtain `k nil` with no surplus slots. Induction gives the equation.

These variable-arity equations are implemented uniformly: iterate `gather₀ = I`, `gatherᵣ₊₁ k x a = gatherᵣ k (x a)` so `gatherᵣ k x L = k (x L)` for length r. Church iteration builds the repeated arguments, gatherers and fixed-point bodies ([Dynamic.lean](../Submission/Dynamic.lean)); no η-conversion is used.

## 3. Computing a sufficient width without knowing p

### Instrumentation and the second call

Compile **only O and the two outer applications of each call**. Variables and abstractions are homomorphic. At an application the compiled operator and argument a,b are combined by a combinator with equation

```
look_w g a b y₀ … y_{w−1} z = a b y₀ … y_{w−1} g.
```

In effect it replaces slot w (zero-based) of the current stack by g before pushing b. This uses `gather_w` and does not evaluate the replaced argument.

For a trial M_w(g), invoke this compiled O on the actual uncompiled t, with a continuation which immediately invokes the compiled O on the returned value. The second continuation discards its payload, retains the next argument and ignores w more. Supply a **single shared suffix** consisting of Church w and then w copies of I. Both invocations include the two instrumented outer applications. [Meter.load](../Submission/MeterCode.lean#L63) and [Meter.trials](../Submission/MeterTrial.lean#L33) give one λ-program with t, Church w and g as runtime parameters.

Compare this with A then B until a replacement is demanded. Each runtime closure is related to its original syntax: a translated program with related environment, a native subtree corresponding to a painted subtree with related environment, the continuation for f, or a gate g substituted for an original slot with its original syntax retained in the proof. Slots are functions of g; their syntactic partners are independent of g. A native head step just removes a tag in the proof and executes the matching constructor natively. A translated push has exactly the effect in the display; a λ consumes a real slot, since a leading λ with no pending argument cannot reach the prescribed endpoint. Thus padding remains available throughout.

If the simulation reaches f, exactly one real slot remains, of syntax u. Because u is closed it contains neither a tagged native subtree nor f. More precisely, any environment entry actually used in a closed instantiation must itself be closed, so induction on the relation excludes those two cases while allowing gates. Hence the first payload is valid for B with a new continuation: its used parts are compiled code or gates ([Alive.clean](../Submission/MeterCode.lean#L105)). This is why the second call is essential.

### Trial outcomes

With fewer than w real slots at a translated push, only padding after the first cell is affected. At exactly w the first cell is replaced by g permanently. Above w a real slot becomes a gate, possibly duplicated or discarded later. Inserting a gate does not by itself demand it.

Suppose **the second simulation reaches its final observer without first demanding a gate, and the first padding cell is intact there**. All pushes on B are translated. Starting from zero real slots, crossing w would require a push at exactly w and would permanently replace that cell. Each application push preserves total height, and at each λ-pop or final variable head the height equals the real stack length. Thus the complete trace B has height at most w, so p ≤ w. At an early gate hit the simulation covers only a prefix; an intact first cell then does **not** justify this conclusion (see the [seven-argument example](recursive-first-hit-replay.md#worked-example-seven-arguments-and-an-intact-sentinel)).

On the other hand, any replacement of a real slot or the first padding cell requires at least w real slots **before** that push, hence height ≥ w+1, implying w ≤ p by §1. The [simulation](../Submission/MeterSim.lean) is by induction on remaining spine contractions, then on closures and translated syntax. Combining both calls gives the dichotomy [Meter.two](../Submission/MeterTrial.lean#L79):

* p ≤ w and for every g, `M_w(g) = Church w`; or
* w ≤ p and there is **one** k ≤ (p+1)+(w+1) such that for every g, `M_w(g) = g L_g`, with `length L_g = k`.

In the second case the first gate reached sees at most p+1 real arguments plus w+1 padding arguments. Returning a replaced first padding cell is included with k=0. Contents can depend arbitrarily on g; only the count is uniform. In [Hit](../Submission/MeterPad.lean#L62) the quantifiers are `∃ k, ∀ g, ∃ L_g` in that order.

### Recursive first-hit replay

Now define by a fixed point `R(w) = M_w(G M_w (R(w+1)))`. Here is how `G M b` works when b is a Church numeral and M is in the second case with k ≤ 2b+2. Replay M with the selector S(I) of width 2b+2, append that width's Pad and project the second component. By the gate equation and §2 this gives a list of length k. Count its cells, ignoring their contents, to build a function discarding exactly k arguments and returning b. In Lean [count](../Submission/Stacks.lean#L63) yields an arity-(k+1) gatherer, so [discard](../Submission/MeterReplay.lean#L23) supplies one extra dummy. The original call to M with this gate therefore returns b. No equality of replayed and original arguments is assumed, and the *extra padding is appended to the result of M*, justified by β-congruence.

Downward induction from w=p+1 proves `R(w)` is a Church numeral ≥ p. At p+1 only the first case is possible, and the recursive argument need not be evaluated. At a lower width the first case still suffices; in the second, the recursive answer b ≥ p gives k ≤ p+w+2 ≤ 2b+2, exactly what replay needs. This proves by finite β-equations that `R(0)` supplies a width b ≥ p. The program has no p parameter and does not test which case holds. See [Meter.gate](../Submission/MeterReplay.lean#L35) and [Meter.search](../Submission/MeterReplay.lean#L72).

## 4. Reading the exact representative and taking predecessor

Use the computed width b in a [separate simulation of A](../Submission/Bounded.lean). Compile O into closures with an execution component and a quotation component. Execution uses an explicit Scott stack, pushing unevaluated closures at applications and extending the environment at λs. The input t is again native.

To run a native closure apply it to the current stack entries wrapped by S, then append Pad. Its free variables already carry S-wrapped values. By normality it consumes a λ-prefix (there are enough real arguments by A), then calls some `S(a)` on its raw children followed by unconsumed wrapped stack entries. The number of children is ≤ p+1 ≤ b+1 by §1. The reader of §2 gives exactly a and this whole stack. Treat each recovered slot uniformly as a native closure; on a forwarded selector this acts as an alias, since it simply presents its wrapped arguments to the same reader. No test of whether a slot was forwarded is needed. Induction on A proves the simulation, with alias elimination justified by induction on the closure derivation.

At the final f take the quotation component of its sole argument. For a compiled closure this component constructs a binary tree encoding the original de Bruijn syntax, replacing each free occurrence by the quotation of the corresponding environment entry. For a closed instantiation all used entries are closed, so substitution below binders does not shift them. A native painted closure cannot be closed. An alias can quote its referent by the empty-list case of §2. Thus the returned tree is exactly the code of u, **without normalizing u or examining the syntax of t**.

The [construction](../Submission/Observed.lean#L56) yields one λ-term for all inputs. Equal indices give equal trees by deterministic head reduction; equal trees imply equal indices by injectivity of the encoding, Church–Rosser, normality and distinctness of the numerals. Recursive tree comparison gives the required boolean equality E.

Finally search from `x=d₀` on input y, returning x if `E y (S_d x)` and otherwise recurring at `S_d x`. On y=dₙ₊₁ this stops at x=βdₙ. The search is a fixed λ-term; any residual free variables in a representative of the comparator's β-class are closed by substituting I, preserving its equations on closed inputs. This is [Machine.adequate](../Submission/Algebra.lean#L146) and [Search.scan](../Submission/Search.lean#L51). No behavior is required at y=d₀. The zero test is not needed for this implication.

## Definition issues

Rechecked [Support/Tronci.lean](../../shared/Support/Tronci.lean) against [Nour §2.1 and §3.1](https://arxiv.org/html/0905.0574#S3.SS1). No discrepancy identified. Full β in every context (without η) defines conversion, whereas storage requires actual head steps to `f τ`, not conversion at the endpoint. The same closed τ must work for all β-presentations θ, including open ones; the tag presentation uses precisely this quantifier. [Tronci.isStorageOperator_iff_closed](../ClosedOnly.lean) shows that testing only closed presentations gives the same condition for closed numeral data, with the same operator and representatives. Fresh f exists and the trusted arbitrary-continuation lemma follows by substitution.

The numeral hypotheses are the stated closed distinct β-normal terms with closed successor and zero test; the conclusion is one closed predecessor for all positive inputs. [Tronci.storage_nonvacuous](../../tronci_adequacy_implies_storage/Submission/Church.lean) proves that the Church system satisfies both hypotheses, `IsNumeralSystem` and `HasStorageOperator`, without assuming a predecessor. The construction works with ordinary λ-terms modulo β only for implementing programs, not for weakening storage. This does not assert a System F typing or settle Krivine's alternative with substituted open representatives.
