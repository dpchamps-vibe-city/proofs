# A nonadequate numeral system

**A successor and a zero test do not guarantee a predecessor.** This is Karim Nour’s [1996 theorem, §3](https://arxiv.org/html/0905.0551v1#S3) for the pure untyped λ-calculus. Lean and NanoDa both accepted the [proof](Submission.lean).

```lean
theorem tronci_nonadequate_numeral_system : ∃ d : Nat → Term,
    IsNumeralSystem d ∧ ¬ IsAdequate d
```

A [numeral system](../shared/Support/Tronci.lean#L143) consists of distinct closed β-normal terms with a closed successor and a closed zero test. It is **adequate** if one closed term `P` satisfies `P dₙ₊₁ =β dₙ` for every `n`. Nothing is required of `P d₀`. The [statement](Challenge.lean) makes no claim about storage, so this is not a counterexample to [Tronci’s conjecture](../tronci_storage_implies_adequacy/README.md).

## 1. Build the numerals, successor and zero test

Let `pₙ` ignore its first `n` arguments and then act as the identity. Pair it with a flag that says whether the index is zero. With `⟨a,b⟩ = λs.s a b` and Church booleans `T` and `F`, the first three numerals are:

```text
d₀ = ⟨T, λx.x⟩
d₁ = ⟨F, λa.λx.x⟩
d₂ = ⟨F, λa.λb.λx.x⟩
```

The pairs are closed and β-normal. Their second components have different numbers of binders, so the numerals are distinct. Applying a pair to `T` selects the flag; applying it to `F` selects `pₙ`. That gives both operations:

```text
Z = λd.d T                Z d₀ =β T,  Z dₙ₊₁ =β F
S = λd.⟨F, λx.(d F)⟩     S dₙ =β ⟨F, λx.pₙ⟩ = dₙ₊₁
```

**A correction to §3.** The English text puts `pₙ₊₁` in `dₙ₊₁`; the French summary puts `pₙ` there. We follow the English indexing. The printed successor `λd.⟨F, λx.d⟩` wraps the entire pair: even at zero it gives `λx.d₀` instead of `λx.p₀` in the second component. The [Lean proof of `successor`](Submission/NonadequateNumeralSystem.lean#L46) verifies the corrected projection `d F` for every index.

## 2. Rule out a predecessor

Applying a payload to one dummy argument removes a binder. The difficulty is deciding **when to restore the zero flag**. If `P` were a predecessor, the following test, with distinct free variables `x` and `y`, would recognize one among all positive numerals:

```text
C[z] = Z (P ⟨F,z⟩) x y
C[p₁]   =β x
C[pₙ₊₂] =β y    for every n
```

By [weak-head factorization](Submission/Standard.lean#L103), the first equation gives a computation to `x` that contracts only redexes along the application spine. [The `observe` lemma](Submission/Nour.lean#L73) follows that computation with `z` left open. Until the computation needs `z`, each step works for every substitution. There are two possibilities:

- It returns `x` without consulting `z`. Then `C[p₂]` also returns `x`, contradicting the second equation.
- It reaches `z` with some fixed number `k` of arguments. Substitute `pₖ₊₂`. It discards all `k` arguments, even if they contain `z`, and leaves `p₂`. But the second equation requires `y`. The closed abstraction `p₂` and the free variable `y` are distinct β-normal forms, so they cannot be β-convertible.

This proves [`no_test`](Submission/Nour.lean#L93), which [`not_adequate`](Submission/NonadequateNumeralSystem.lean#L65) applies to the proposed predecessor.

**Nour has three cases; we have two.** It is the same argument, arranged differently. Nour uses the same test, but he runs it with the payload left unknown (his `ν`, our `z`) and asks which variable ends up at the head of the result:

- `x`: then `C[p₂]` cannot give `y`.
- `y`: then `C[p₁]` cannot give `x`.
- the unknown itself, with `k` arguments: then `C[pₖ₊₂]` leaves `p₂`, not `y`.

We start instead from the run at `p₁`, which we already know ends in `x`, and replay it with the payload unknown. His `y` case cannot happen in a run that ends in `x`, so it never comes up. Our first possibility is his `x` case, and our second is his third.

## Proof and verification

From the repository root, with the [judge prerequisites](../../README.md#scripts) installed:

```sh
ws=targets/open-type-theory/tronci_nonadequate_numeral_system
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect d2722896413f60157a75ddf007958af3ecbb66d5d9699788ba13070ec070f056 "$ws"
```

The pinned judge returned `ACCEPTED tronci_nonadequate_numeral_system` on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, and both kernel checks passed.
