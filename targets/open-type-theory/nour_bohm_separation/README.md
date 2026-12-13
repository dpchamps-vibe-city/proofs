# Böhm separation

**Any two distinct closed βη-normal terms can be sent to different Church booleans by one closed λ-term.** The [Lean proof](Submission.lean) establishes Böhm’s theorem as stated in [Nour, §2](https://arxiv.org/html/0905.0755#S2). The [two-function counterexample](../nour_two_function_counterexample/README.md) uses it to distinguish the numerals `d₀` and `d₁`.

```lean
theorem nour_bohm_separation (U V : Term) (cu : U.Closed) (cv : V.Closed)
    (nu : BetaEtaNormal U) (nv : BetaEtaNormal V) (ne : U ≠ V) :
    ∃ B : Term, B.Closed ∧ Conv (B ⬝ U) T ∧ Conv (B ⬝ V) F
```

[Normality](../shared/Support/Nour.lean#L29) excludes both β- and η-redexes. The equations `B U =β T` and `B V =β F` use [β-conversion alone](../shared/Support/Tronci.lean#L98).

## 1. Separate heads and arguments with collectors

A normal form, after its leading lambdas, looks like `x M₁ … Mᵣ`. We want to follow a path to the first difference between the two terms. The same variable `x` can occur several times on that path, so replacing it by a fixed projection could force us to take the wrong branch.

The induction proves a [stronger statement, `Apart`](Submission/Bohm.lean#L101), for **open terms**. For any two desired answers, it supplies one substitution and one stack of arguments, both shared by the two inputs. The substitution maps each free variable `x` to a [collector](Submission/Bohm.lean#L68) with a tag and a common arity `k`:

```text
Cₓ a₁ … aₖ p  =β  p tagₓ a₁ … aₖ
```

Supply padding arguments up to `k`, then a selector `p`. Each visit to `x` can now use its own selector.

- [Different argument counts](Submission/Bohm.lean#L132): the longer application reaches its selector first. That selector returns one answer and discards the rest of the stack. The shorter application treats it as padding and reaches a later selector returning the other answer.
- [Different heads](Submission/Bohm.lean#L156) with equal counts: give the two heads different tags and select the tag.
- [Same head and count](Submission/Bohm.lean#L172): select a pair of differing arguments and continue with the distinguishing stack for that pair.

## 2. Open binders without losing the difference

When both terms begin with a lambda, open both bodies with the same fresh variable `x`. When only one does, [compare](Submission/Bohm.lean#L334) `λx.M` and `N` by comparing `M` and `N x`, with `x` fresh for `N`. If these were identical, `λx.M` would have been an η-redex.

The fresh variable is for comparison. To build the separator, [`lift`](Submission/Bohm.lean#L324) prepends **the collector `Cₓ`** to the stack found for the opened pair. Both inputs receive it: `(λx.M) Cₓ =β M[Cₓ/x]` and `N Cₓ = (N x)[Cₓ/x]`. This is how collectors reach bound occurrences inside closed terms.

The [induction](Submission/Bohm.lean#L350) counts a lambda as 3 and an application or variable as 1. Removing a lambda pays for adding `x` and an application, so the total weight decreases. Its initial value bounds every argument count and supplies `k`.

At the closed roots, the substitution leaves both inputs unchanged. [Abstracting the stack’s input and closing the remaining free variables](Submission/Bohm.lean#L378) gives the required `B`.

## Proof and verification

The pinned judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, Lean default and NanoDa all passed. From the repository root:

```sh
ws=targets/open-type-theory/nour_bohm_separation
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 74ed1cd8ecae198e1bf24fa566e61ed22487a60a68bbf158b4373d8f156a3b26 "$ws"
```

Both workspaces contain a physical copy of the [same proof module](../shared/Proofs/Nour/Submission/Bohm.lean), so the judge can check each submission independently.
