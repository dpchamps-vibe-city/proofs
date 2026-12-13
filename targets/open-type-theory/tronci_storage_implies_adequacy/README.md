# Storage implies adequacy

**Every numeral system with a proper storage operator has a closed predecessor.** This is Tronci’s conjecture for the pure untyped λ-calculus ([Nour, §3.1](https://arxiv.org/html/0905.0574#S3.SS1)). Together with [Nour’s Theorem 8](../tronci_adequacy_implies_storage/README.md), the [Lean proof](Submission.lean) establishes that proper storage and adequacy are equivalent.

```lean
theorem tronci_storage_implies_adequacy :
    ∀ d : Nat → Term, IsNumeralSystem d → HasStorageOperator d → IsAdequate d
```

A [numeral system](../shared/Support/Tronci.lean#L143) consists of distinct closed β-normal terms `d₀, d₁, …` with a closed successor `S` and a closed zero test. A [storage operator](../shared/Support/Tronci.lean#L164) is one closed term `O` such that, for each `n`, there is a fixed closed `uₙ =β dₙ` satisfying

```text
O θ f  ≻  f uₙ       for every θ =β dₙ and fresh variable f.
```

Here `=β` means β-conversion without η, while `≻` means actual head reduction. The output must be **the same syntax** up to α-renaming, even for open presentations `θ`. The representative `uₙ` need not be normal.

## Proof idea

If we can decide equality of numerals, we can find the predecessor of `y` by trying `x = d₀, d₁, …` until `S x` equals `y`. The fixed representatives suggest an equality test: compare their syntax trees. But `O` hands `f` a λ-term, **not a description of that term**.

The main construction is a single λ-term `Q` satisfying `Q dₙ =β code(uₙ)` for every `n`. We build it in two steps: show how to read back the stored term given a bound on the arguments the input supplies, then compute such a bound from the input itself.

## 1. Read back the stored term given a width

Fix `t = dₙ` and `u = uₙ`. In the proof only, [paint](Submission/Paint.lean) every node of `t`, including variables, by wrapping it in a redex `(λz.node) m` with `z` unused and `m` fresh. The painted term is β-convertible to `t`, so

```text
A:  O (paint t) f  ≻  f u.
```

Any untouched input subtree would still contain `m`. Since `u` is closed, none can survive in the answer. This is what lets us reconstruct `u` from the known program `O` without inspecting the syntax of `t`.

[Compile `O`](Submission/Adapt.lean#L68) into closures that can both run their code and build a syntax tree from that code and their environment. The input `t` runs unmodified. When control passes to it, the simulator supplies its pending arguments wrapped in functions called *selectors*. Because `t` is normal, after consuming its leading binders it calls a selector with its own arguments followed by any unused selectors.

Suppose each such call contributes at most `b+1` arguments of its own. A [sliding reader](Submission/Window.lean#L94) appends `b+1` dummy selectors and a stop marker. It looks one position past the first `b+1` arguments. A selector there tells it to collect the first argument and slide one place; the stop marker tells it that only padding remains. This recovers the selected closure and the entire argument list without evaluating any unknown argument.

The [simulation](Submission/Bounded.lean#L24) can now follow A to `f`. Its sole argument represents the closed term `u`, so [reading its syntax component](Submission/Expose.lean#L78) yields exactly `code(u)`. The width restriction applies only to calls actually made, not to unused branches of `t`.

## 2. Compute a sufficient width

Since `u =β t`, storage also gives a second trace with the **same** answer:

```text
B:  O u f  ≻  f u.
```

Let `p` be the largest number of arguments on the left spine of any term in B. Because `t` is the normal form of `u`, B can expose each constructor of `t` as A removes its paint. [Each step of A matches zero or more steps of B](Submission/Paint.lean#L135), and a still-wrapped subtree adds at most one application to the spine. Thus [A has height at most `p+1`](Submission/Meter.lean#L57). Each visited input head puts all its arguments on that spine, so any `b ≥ p` suffices.

The program does not know `p`. It [tries widths starting at zero](Submission/MeterReplay.lean#L72). Each trial runs an instrumented `O` on `t` and, if the first call completes, again on its output. The second call matters because `t` can push arguments without instrumentation, whereas the closed output contains no surviving native input subtree.

A [trial](Submission/MeterTrial.lean#L79) at width `w` either returns `w` with `p ≤ w`, or invokes a fallback function, which can happen only if `w ≤ p`. In the latter case, [recursive first-hit replay](notes/recursive-first-hit-replay.md) lets the fallback discard exactly its pending arguments and return the answer from width `w+1`. At `p+1` only success is possible. Downward induction therefore proves that one λ-term `W` returns a Church numeral `b ≥ p` on input `t`, without receiving either trace.

## 3. Compare codes and search

[Church iteration](Submission/Dynamic.lean#L147) builds the reader for any width, so we can [combine the two steps](Submission/Observed.lean#L82) into one program with `O` compiled in:

```text
Q t  =β  extract_O (W t) t  =β  code(u).
```

Equal indices give identical codes by storage. Conversely, [equal syntax trees](Submission/Quote.lean#L64) give identical representatives, hence β-convertible numerals. By Church–Rosser and normality these numerals are identical, and by distinctness their indices agree.

Let `E` [compare](Submission/Quote.lean#L32) the two trees returned by `Q`. Use self-application to define the [search](Submission/Search.lean#L51):

```text
P y       =β scan y d₀
scan y x  =β (E y (S x)) x (scan y (S x))
```

For `y = dₙ₊₁`, the first true comparison occurs at `x =β dₙ`. Thus [one closed predecessor](Submission/Algebra.lean#L146) satisfies `P dₙ₊₁ =β dₙ` for all `n`. No behavior is required at zero, and this direction does not use the zero test.

## Proof and verification

[Submission.lean](Submission.lean) applies [Machine.Meter.sufficient](Submission/MeterReplay.lean#L96) to the [challenge](Challenge.lean). The pinned judge **ACCEPTED** the theorem on 2026-12-13 UTC: statement comparison, permitted-axiom check, Lean default and NanoDa all passed. From the repository root:

```sh
ws=targets/open-type-theory/tronci_storage_implies_adequacy
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 04aa9cd699dceaf9ba8b19244381b50eb24ce873244f7ab5243339ff76314663 "$ws"
```

See the [first review](first-independent-review.md) and [reproduction instructions and hashes](second-independent-review.md#5-reproducibility-and-scope). The recorded source-manifest hash uses `en_US.UTF-8` collation for `Submission/*.lean`.

- [Informal proof](notes/tronci.md) — the two simulations, reader equations and definition checks.
- [Recursive first-hit replay](notes/recursive-first-hit-replay.md) — how the width search works, with a [seven-argument example](notes/recursive-first-hit-replay.md#worked-example-seven-arguments-and-an-intact-sentinel).
- [Lean module guide](notes/modules.md) — the final proof path and earlier special cases.
- [Follow-up Lean checks](../tronci_adequacy_implies_storage/README.md#review-checks) — [Church numerals have a storage operator](../tronci_adequacy_implies_storage/Submission/Church.lean), and [testing only closed inputs suffices](ClosedOnly.lean).
- [Research history](notes/research.md) and [experiments](notes/experiments.md) — earlier approaches, sources, search bounds and scripts.
