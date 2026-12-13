# Bluebirds and mockingbirds do not generate a fixed-point combinator

**No closed term built from `B`, `ω` and application is a fixed-point combinator, even up to conversion.** The [Lean proof](Submission.lean) constructs an algebra in which `Y x` and `x (Y x)` differ for every closed `Y`.

```lean
theorem bomega_fpc_not_exists :
    ¬ ∃ Y : Term, Y.Closed ∧ IsFixedPointCombinator Y
```

[The trusted syntax](Support/BOmega.lean) has application and variables as well as `B` and `ω`. The rules are `B f g a → f (g a)` and `ω a → a a`, closed under application contexts. Conversion permits steps in both directions. The result excludes a uniform closed `Y`, not individual fixed points. The model adapts [Imamura, §§2–3](https://arxiv.org/html/2609.21765v2); the paper also allows the identity combinator, which this target does not model.

## 1. Describe finite calls and unfinished runs

[Evaluation.lean](Submission/Evaluation.lean) gives a partial finite call relation on syntax trees: an application of `B f g` evaluates `g a` before the outer call, `ω` duplicates its argument, and other heads form a tree. Finite results are unique, strictly bigger than the argument, and retain its rightmost variable marker. [Calls.lean](Submission/Calls.lean) follows the first unresolved call with a deterministic transition and a variable-count offset. States with a common descendant represent the same run; adding to the offset induces an action on runs.

## 2. Interpret conversion in a total algebra

[Model.lean](Submission/Model.lean) interprets a call as its finite output or, when no such output exists, its run. A finite function applied to a run shifts the offset by the function’s variable count. Both combinator equations hold in this total algebra, so all conversions preserve interpretation.

## 3. Separate a term from its proposed fixed-point equation

[Progress.lean](Submission/Progress.lean) proves that a run with a rightmost variable in the argument cannot equal its shift by one: comparability of descendants would contradict a strictly increasing lexicographic rank. Runs from variable-free calls also differ from that shift, since the offset is then unchanged along each path. [Separation.lean](Submission/Separation.lean) shows that applying `x` on the left either makes a bigger finite tree or shifts a run by one. Thus `Y x` cannot convert to `x (Y x)` for any closed `Y`.

## Proof and verification

The judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-12; statement comparison, the permitted-axiom check, Lean default and NanoDa passed. From the repository root:

```sh
ws=targets/open-type-theory/bomega_fpc_not_exists
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 372e1a458cfecafb08cf5145fb066fad2733892c89bcdfd946c575c6fbe52018 "$ws"
```

The [proof notes](../notes/bomega.md) give the model’s equations, rank argument, and experimental checks in more detail.
