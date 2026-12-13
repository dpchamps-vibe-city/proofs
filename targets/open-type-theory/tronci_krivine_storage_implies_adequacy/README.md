# Krivine storage implies adequacy

**Every numeral system with a Krivine storage operator has a closed predecessor.** The [Lean proof](Submission.lean) establishes Tronci’s conjecture in the pure untyped λ-calculus, as Nour states it (1997, §3.1), even when the stored term may vary with the presentation of the numeral.

```lean
theorem tronci_krivine_storage_implies_adequacy :
    ∀ d : Nat → Term, IsNumeralSystem d → HasKrivineStorageOperator d → IsAdequate d
```

A [numeral system](../shared/Support/Tronci.lean) consists of distinct closed β-normal terms `d₀, d₁, …` with a closed successor `S` and a closed zero test. Adequacy asks for one closed `P` such that `P dₙ₊₁ =β dₙ` for every `n`. There is no condition on `P d₀`.

## What changes with open templates?

[Krivine storage](../shared/Support/TronciKrivine.lean#L45) requires one closed operator `O` and, for each `n`, a fixed template `τₙ =β dₙ` such that

```text
O θ f  ≻  f (σ(τₙ))     for every θ =β dₙ and fresh f, for some substitution σ.
```

Here `≻` is actual head reduction, and `=β` is β-conversion without η. The template must be convertible to the numeral **before substitution**. The presentation `θ` may be open, and the substitution may use `f`. The proof below applies storage to open presentations. That is not an extra assumption: for closed numerals, requiring the test only on closed presentations gives the same predicate ([`ClosedOnly.equivalent`](notes/adversarial-proofs/Closed.lean)).

The [proper-storage proof](../tronci_storage_implies_adequacy/README.md) reads back the same closed term on every presentation. That argument cannot be applied directly here. For example, the [Church storage operator](../shared/Support/TronciKrivine.lean#L277) can deliver this argument at zero:

```text
(λz.d₀) (θ f)
```

Its syntax depends on both `θ` and `f`, but one β-step discards that entire argument. The proof below recovers the syntax of the **normal form** `dₙ` without needing to read the discarded parts.

## How the proof works

Start with [`KRead.reader`](Submission/KReader.lean#L10). It shows that there is a single λ-program `Q`, depending only on `O`, such that `Q dₙ =β code(dₙ)` for all `n`. The program receives the numeral itself, not its syntax, its index, or the template. The Lean proof establishes existence: `Q` is a β-class, and no explicit predecessor term is written out.

### 1. Identify what can be erased

Fix `t = dₙ`. In the proof only, make two presentations of `t` by wrapping every node `a` in one of two ways, with `z` unused, `m` a free marker distinct from `f`, and `I` the identity:

```text
(λz.a) m                    (I (λz.a)) m
```

The two head reductions stay in step except that removing a wrapper on the right takes one extra contraction. Both returned arguments are instances of the same template. At a surviving wrapper the left children differ in shape (an abstraction versus an application), while the right children are free markers. So if the template specifies an application there, both children must be free variables.

[`Twin.mask`](Submission/KTwin.lean#L126) shows that replacing surviving wrappers and occurrences of `f` by a hole `m` changes only free-variable occurrences or applications of two free variables in the template. Neither contains a β-redex. [`Mask.preserves`](Submission/KMask.lean#L93) follows the template’s reduction to its closed normal form, where no holes can remain. Thus the stripped term `u` still satisfies `u =β t`.

### 2. Find a sufficient stack bound

Storage now gives a second run `O u f ≻ f y`, even though `u` may be open. If this run has at most `p` pending arguments at any point, the first marked run has at most `p+1` ([`boundA`](Submission/KTrial.lean#L22)): each of its steps is matched by zero or more steps of the second run, and at matched states only a wrapper still at the head adds an argument. The second output `y` need not equal the first.

The [width search](Submission/MeterReplay.lean) tries one width at a time. Each trial starts an instrumented storage call. If that call reaches its continuation without demanding a gate, the continuation passes the **actual** first result to a second instrumented call. Either call can stop early at a gate, and the search may replay a trial with a different gate. [`Safe.erase`](Submission/KPorts.lean#L26) changes only the syntax used in the proof, not the value passed at runtime. In the reference run on `u`, a hole at the head would be stuck at `m` and could not reach `f`. This lets the [simulation](Submission/KSim.lean) and [two-pass trial](Submission/KTrial.lean#L64) certify a sufficient width without inspecting the holes or knowing `p` in advance.

### 3. Normalize partial syntax and search

With that width, the [extractor](Submission/KExtract.lean#L106) recovers a partial tree for `u`. At a hole, the purported code may be anything, even a divergent computation. Comparing these trees directly could therefore diverge. Instead, the [lazy normalizer](Submission/KLazy.lean#L66) exposes the head first and performs [substitution on partial codes](Submission/KPartial.lean#L81) without evaluating unused arguments. Since `u` has closed normal form `t`, the result is the exact code of `t`.

[Comparing the codes](Submission/KReader.lean#L29) gives an equality test on numerals. The [predecessor search](Submission/Equality.lean#L43) starts at `x = d₀` and advances to `S x` until `S x` equals the input. On `dₙ₊₁` it returns `dₙ`. This is the only step that uses successor; the zero test is never needed.

Together with [Nour’s Theorem 8](../tronci_adequacy_implies_storage/README.md) and the [inclusion of proper storage in Krivine storage](../shared/Support/TronciKrivine.lean#L60), this gives equivalence **for numeral systems**. An individual Krivine operator [need not be proper](../shared/Support/TronciKrivine.lean#L354).

## Verification and further reading

The pinned judge accepted the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, Lean default and NanoDa all passed. To check this workspace alone, run from the repository root:

```sh
ws=targets/open-type-theory/tronci_krivine_storage_implies_adequacy
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 957958d493a5df6be42adb65e018eb2065c1864959d66b929509e768f2d84dd3 "$ws"
```

Two independent reviews ([first](first-independent-review.md), [second](second-independent-review.md)) judged a clean copy again and compared the trusted definitions with Nour’s text. The first review’s [additional Lean proofs](notes/adversarial-proofs/) were accepted by the judge against that review’s own [challenge file](notes/adversarial-proofs/robust/Challenge.lean.in). They are not pinned targets. They show:

- `ClosedOnly.equivalent`: for closed numerals, testing only closed presentations gives the same storage predicate.
- `noZeroTestNeeded`: a successor and a Krivine storage operator give a zero test as well as a predecessor.
- `stronger`: each operator has one quoter and one discriminator that work for every family of distinct closed normal terms it stores.

**Scope.** The statement is the one Nour attributes to Tronci. Nour’s reference list has no entry by Tronci, and Tronci’s own wording was not located. No expert review of the source interpretation or of priority is claimed.

- [Detailed argument, experiments and definition checks](../notes/tronci_krivine.md)
- [How the width search works, with a worked example](../tronci_storage_implies_adequacy/notes/recursive-first-hit-replay.md)
- Nour, [Tronci’s conjecture and the open-template remark, §3.1](https://arxiv.org/html/0905.0574#S3.SS1) and [*On Storage Operators*, §§3–4](https://arxiv.org/html/0905.1099#S3)

The files in `Submission/` are physical copies for the judge. Edit the [canonical helpers](../shared/Proofs/Tronci/Submission/) and run `bash targets/open-type-theory/shared/Proofs/sync.sh` to refresh them.
