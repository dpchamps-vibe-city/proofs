# Recursive first-hit replay

How can a pure λ-term find out how many arguments to ignore when it cannot inspect its own stack?

Suppose a computation hands control to a fallback function `g`, the **gate**, in this position:

```text
g a₁ a₂ … aₖ
```

Even if the gate already knows the answer, it cannot simply return it. That would apply the answer to the remaining arguments. Ignoring too many arguments would instead leave a function waiting for more. The gate needs the **exact** count `k` to return even an **approximate** bound.

The solution is to obtain a safe upper bound recursively, then **repeat the same trial with a different gate** that can count within that bound. The replay may receive different arguments. What makes the construction work is that the number of arguments at the *first demand* for the gate is independent of the gate's implementation.

[Trial](#the-two-pass-trial) · [Replay](#how-the-gate-returns-an-answer) · [Worked example](#worked-example-seven-arguments-and-an-intact-sentinel) · [Proof and notes](#proof-and-notes)

## What the bound is for

The [Lean proof](Submission.lean) of Tronci's conjecture ([Nour, §3.1](https://arxiv.org/html/0905.0574#S3.SS1)) constructs a closed predecessor from a closed storage operator `O` in the pure untyped λ-calculus. The [numeral system](../shared/Support/Tronci.lean) consists of distinct closed β-normal terms `dₙ` with a successor and zero test.

The [converse, Nour’s Theorem 8](../tronci_adequacy_implies_storage/README.md), constructs a storage operator from a predecessor. Both proofs use the same definitions, so for these numeral systems **proper storage is equivalent to adequacy**.

Fix `t = dₙ`. By [proper storage](../shared/Support/Tronci.lean#L164), there is a single closed term `u =β t` such that for **every** presentation `θ =β t` and fresh variable `f`, the head reduction `O θ f ≻ f u` delivers that **exact** `u`. It need not be normal.

The proof uses two finite traces:

```text
A:  O (paint t) f  ≻  f u       B:  O u f  ≻  f u
```

`≻` means actual head reduction on syntax modulo α. Program equations below use β-conversion (`=β`), without η. We write `C(w)` for the Church encoding of a width, whether or not the input system uses Church numerals. A stack is a sequence of pending arguments, top first: `g · [x,y]` means `g x y`.

* **A tracks the unknown input.** In the proof only, wrap every node of `t` in a vacuous redex `(λz.node) m` with a fresh free marker `m`. This preserves its β-class. Any surviving painted subtree would expose `m` in the syntax of the result, impossible because `u` is closed. The program receives `t` itself, never its syntax or a painted copy.
* **B supplies the reference height.** Storage applies again because `u =β t`. Let `p` be the maximum left-spine height along B, counting the endpoints: `h(a b) = h(a)+1`, and variables and abstractions have height zero. This is a finite number in the proof, **not an input to the program**.

Why does B tell us about A? Since `t` is normal, a reduction from `u` to `t` can expose each constructor by spine steps as needed. [The paint simulation](Submission/Paint.lean) matches each step of A by zero or more steps of B. A still-wrapped subtree has height one, so the mismatch costs at most one application on the left spine, not one per node. Thus [A has height at most `p+1`](Submission/Meter.lean#L57).

When a visited input head exposes its children, they are all on that spine. A reader that accepts `b+1` arbitrary children therefore suffices whenever `b ≥ p`. Unvisited branches need no bound.

## The two-pass trial

For each guess `w`, define `M_w(g)` using the fixed operator `O` and the same native input `t`. This is **one** trial, with two calls to the instrumented operator:

```text
native t ──► compiled O ──► first continuation ──► compiled O ──► finish
                          passes the payload on                 keeps the sentinel
            └────────── shared suffix: C(w), then w copies of I ──────────┘
```

Here `I = λx.x`. The first padding cell, initially `C(w)`, is the **sentinel**. `finish` ignores the second payload, retains this cell and discards the other `w` cells. There is no fresh padding between calls.

Compile applications in `O` and the two outer applications of **each** invocation, leaving `t` untouched. The [replacement combinator](Submission/MeterCode.lean#L12) satisfies

```text
look_w g a b y₀ … y_{w−1} z =β a b y₀ … y_{w−1} g
```

In this equation `a` is the operator and `b` its argument. The combinator replaces slot `w` (zero-based) **before** pushing `b`. It does not inspect `z`. The suffix guarantees enough arguments for this operation. If `r` real arguments are already pending, [three cases](Submission/MeterPad.lean#L34) describe the effect:

| Before the push | What slot `w` holds | Effect |
|---|---|---|
| `r < w` | Padding after the sentinel | Only a cell that `finish` ignores changes. |
| `r = w` | The sentinel | The trial replaces it with `g` and never restores the original cell. |
| `r > w` | A real argument | Its replacement can be copied, dropped, or eventually demanded. |

**Writing a gate is not hitting it.** The simulation stops the first time a replacement would have to act as the head. If neither call demands one, `finish` returns the sentinel. Returning a replaced sentinel is also a hit, with **zero** pending arguments.

Why call `O` twice? Native `t` can push several arguments without going through `look_w`. The first call alone can miss a crossing. If it reaches its continuation, [closedness of the payload](Submission/MeterCode.lean#L105) rules out any still-used native fragment or old observer, but allows gate replacements. Consequently every push in the second simulation, up to a hit, is instrumented.

If the second simulation **reaches its final observer without an earlier hit and the sentinel is intact**, then B never crossed `w`: a first crossing would have replaced the sentinel. An intact sentinel at an early hit says nothing about the rest of B.

## The first-hit invariant

[Meter.two](Submission/MeterTrial.lean#L79) proves the following alternatives for each `w`:

```text
Success:  p ≤ w   and   ∀ g, M_w(g) =β C(w)

Hit:      w ≤ p   and   ∃ k ≤ (p+1)+(w+1),
                           ∀ g, ∃ L_g,  length(L_g) = k  and  M_w(g) =β g · L_g
```

The [quantifier order](Submission/MeterPad.lean#L62) **`∃ k, ∀ g, ∃ L_g`** is the point. A different length for each gate would make measuring one gate useless for another. Requiring the same list would be too strong: some slots may themselves contain `g`.

[Meter.simulation](Submission/MeterSim.lean#L11) follows the source computation for all gates at once. Each slot has fixed source syntax and a runtime value that is a function of `g`. Until the first demand, the source tells us which pushes and pops to perform. At a gate head the proof stops *before* using its behavior. The stack has a fixed number of slots, even though filling them with values depends on `g`. There is no such claim about later hits.

The two bounds in the hit case have different origins. A replacement that matters requires at least `w` real slots **before** a translated push, so the source height is at least `w+1` and at most `p+1`. This gives `w ≤ p`. At a hit there are at most `p+1` real arguments plus the trial's `w+1` padding cells, giving the bound on `k`.

## How the gate returns an answer

Use a fixed point, starting at width zero. Suppressing the fixed input, [the defining equation](Submission/MeterReplay.lean#L61) is

```text
R(w) =β M_w(G M_w (R(w+1)))               W t =β R(0)
```

There is no conditional testing for overflow. The recursive call is *inside the gate*. A successful trial returns `C(w)` regardless of its gate, so it need not evaluate the recursive call.

In the hit case, assume for now that `R(w+1) =β C(b)` with `b ≥ p`. Then

```text
k ≤ (p+1) + (w+1) ≤ 2b+2 = q              since w ≤ p ≤ b.
```

This is enough room to replay. The **trial still uses `w`**; only the **reader** uses `q`.

1. **Replay with a selector.** Set `s = sel_q(I)` and run `M_w(s)`. Append the reader's `Pad_q` (`q+1` copies of `s` followed by a stop marker) to the **result** of the trial. By β-congruence this is `s · L_s · Pad_q`. Changing the trial's own suffix would not justify that equation.
2. **Recover a list.** [Window.run](Submission/Window.lean#L94) turns this into `⟨I, stack(L_s), I⟩`. Take the middle field. The reader slides one position at a time, using the slot at index `q+1` as control. Since `k ≤ q`, that slot is in the added padding: a selector says “continue” and the final marker says “stop”. It never has to evaluate an arbitrary argument to recognize the end.
3. **Discard by length.** [count](Submission/Stacks.lean#L63) turns the Scott list into an argument gatherer of arity `k+1`. [discard](Submission/MeterReplay.lean#L23) supplies a dummy to account for the extra one. It now ignores exactly `k` arguments and returns `C(b)`, including when `k = 0`.

Write `h = G M_w C(b)` for the original gate. The [gate proof](Submission/MeterReplay.lean#L35) uses the hit equation twice, once with `h` and once with `s`:

```text
M_w(h)  =β  h · L_h
        =β  (discard (stack L_s) C(b)) · L_h
        =β  C(b)                                 because |L_s| = |L_h|
```

The replay runs the same trial from the beginning. It needs neither a saved machine state nor the values of the original arguments.

### Why recursion bottoms out

[Meter.search](Submission/MeterReplay.lean#L72) proves the equations by downward induction from `p+1` to `0`. At `w = p+1` a hit is impossible because it would require `w ≤ p`. At each lower width, success already supplies a sufficient answer, and a hit returns the next width's answer by the gate argument above. At `w = p` either alternative is allowed by the inequalities.

The result is a finite β-conversion `W t =β C(b)` with `b ≥ p`. The proof needs no runtime test against `p` and does not require `b` to be minimal. Only the number of arguments discarded at each hit has to be exact.

Lean constructs a single `W` before choosing the input index `n`. [Machine.V](Submission/Algebra.lean) represents ordinary λ-terms modulo β-conversion; its fixed point is implemented by self-application. [Church iteration](Submission/Dynamic.lean) builds the varying selectors and padding, and [Meter.trials](Submission/MeterTrial.lean#L33) builds the varying trials. The program never receives a trace or a stack-inspection primitive.

## Worked example: seven arguments and an intact sentinel

Consider the local two-trace example from the [second review](second-independent-review.md#1-findings). It illustrates a trial, not a proposed numeral system. Application associates to the left.

```text
I = λx.x                         t = λx.x I I I I
J = λz b c d u f.f u             H = λa.J I
O = λy f.y H t f

O t f  ≻  t H t f  ≻  H I I I I t f  ≻  J I I I I t f  ≻  f t
```

Here `u = t` and `p = 6`. The painted trace reaches height **seven** just before removing the tag around the head variable bound to `H`: six ordinary arguments and one marker. This realizes the `p+1` bound.

At `w = 3`, native `t` supplies four arguments without instrumentation. After `H` consumes the first, the next translated push sees the following stack. Hats denote compiled copies in `O`; `again` is the first continuation.

```text
slot                 0  1  2  3  4     | shared suffix
before pushing I     I  I  I  t̂  again | C(3)  g  g  g
replace slot 3       I  I  I  g  again | C(3)  g  g  g
```

`J` passes the replaced payload to `again`. The second invocation therefore uses `g` as its input and demands it with **three real arguments and four padding cells**:

```text
M₃(g) =β g Ĥ t̂ finish₃ C(3) g g g
```

The sentinel `C(3)` is intact even though `3 < p`. And the last three slots contain `g` itself, so their values change with the choice of gate. The count stays seven.

| Trial width `w` | First demand or result | What `R(w)` returns |
|---|---|---|
| `0, 1, 2` | Hits with `k = 2, 3, 4`, respectively | `C(6)` after discarding `k` slots at each level |
| `3` | Hit with `k = 7` in the second call | `C(6)` after discarding seven slots |
| `4` | Hit with `k = 6` in the first call | `C(6)` after discarding six slots |
| `5` | `finish` returns the replaced sentinel, `k = 0` | `C(6)` with no slots to discard |
| `6` | Success with the original sentinel | `C(6)` without needing `R(7)` |

Read the middle column down and the last column up. In particular `R(4)` supplies `b = 6` to the width-three gate. It uses a width-`14` reader to replay **width three**, counts seven cells, and lets `C(6)` pass through. The first-hit arity need not increase with the guess.

## From a width to a predecessor

The meter's output is a width, not the numeral index. A **separate** [bounded simulation](Submission/Bounded.lean) runs the input against a version of `O` whose closures carry execution and syntax components. The same sliding reader now recovers up to `b+1` raw children followed by any forwarded selectors. At the final observer the closure is closed, so [its syntax component](Submission/Expose.lean#L78) encodes exactly `u`. This constructs code from the fixed program and its environment; it is not a primitive for quoting `t` or normalizing arbitrary λ-terms.

[Comparing the codes](Submission/Observed.lean#L56) decides equality on numerals. The same index yields the same stored syntax; equal codes imply identical representatives, hence β-convertible numerals, which are equal by normality and distinctness. On input `y = dₙ₊₁`, [scan](Submission/Search.lean#L51) from `x = d₀` until `S_d x` compares equal to `y`, then return `x`. This gives one closed predecessor. No behavior is required at zero.

## Proof and notes

* [Informal proof](notes/tronci.md) — the full argument, including the sliding-selector equations and the two simulations.
* [Lean module guide](notes/modules.md) — the six meter modules and the other results in `Submission/`. The general proof uses **`MeterReplay.lean`**, not the earlier head-fresh `Replay.lean` approach.
* [Research history](notes/research.md) and [experiments](notes/experiments.md) — the round log, discarded approaches, sources, search bounds and scripts.
* [First review](first-independent-review.md) and [second review](second-independent-review.md) — independent checks and the early-hit qualification incorporated above.
* [Follow-up Lean checks](../tronci_adequacy_implies_storage/README.md#review-checks) — [Church numerals have a storage operator](../tronci_adequacy_implies_storage/Submission/Church.lean), and [testing only closed inputs suffices](ClosedOnly.lean). Both checks are independent of the predecessor construction.

[Submission.lean](Submission.lean) applies [Machine.Meter.sufficient](Submission/MeterReplay.lean#L96) to the [challenge](Challenge.lean). The local judge report (`.judge/report.json`) records **accepted**: statement comparison, permitted-axiom check, Lean default and NanoDa succeeded. The report concerns the submitted theorem, not every historical module or the illustrative trace above. See [reproduction instructions and hashes](second-independent-review.md#5-reproducibility-and-scope). The recorded source-manifest hash uses `en_US.UTF-8` collation for the shell expansion of `Submission/*.lean`.
