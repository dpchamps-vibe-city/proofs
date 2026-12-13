# A counterexample to Nour’s two-function conjecture

**Two fixed primitive recursive unary functions characterize adequacy for every numeral system.** The [Lean proof](Submission.lean) chooses `f,g` before the system `d`. Only the λ-terms representing them may depend on `d`.

```lean
theorem nour_explicit_pair : Primrec f ∧ Primrec g ∧ ∀ d, IsNumeralSystem d →
    ((Rep d f ∧ Rep d g) ↔ Adequate d)

theorem nour_two_function_counterexample : ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧
    ∀ d, IsNumeralSystem d → ((Rep d f ∧ Rep d g) ↔ Adequate d)
```

A [numeral system](../shared/Support/Nour.lean#L39) is an injective sequence of closed βη-normal terms, with **no operations assumed**. `Rep d h` means one term `H` satisfies `H (d n) =β d (h n)` for every `n`. Requiring a closed witness [makes no difference](../shared/Support/Nour.lean#L109). [Adequacy](../shared/Support/Nour.lean#L51) requires closed terms for successor, predecessor on positive inputs, and a Church-boolean zero test.

[Nour’s §4 conjecture](https://arxiv.org/html/0905.0755#S4.p12) asks about representing all total recursive functions of **all arities**. His [Theorem 1, §3](https://arxiv.org/html/0905.0755#S3), credited to Barendregt, says this is equivalent to adequacy. Applying that theorem gives the literal refutation. **This bridge is cited, not mechanized.**

## 1. Encode three operations in two functions

[Sierpiński’s Theorem I](https://doi.org/10.4064/fm-24-1-209-212) puts any countable family of self-maps of an infinite set in a two-generated transformation semigroup. It does not guarantee computable generators. We specialize his three-function lemma (1935, pp. 210–211), using the words `g ∘ fⁱ ∘ g ∘ f³` for `i = 0,1,2`.

Take `f(n) = 2n`. The [four equations](Submission/Pair.lean#L12) for `g` are:

```text
g(8n)   = 2n+1          g(2n+1) = n+1
g(4n+2) = max(n−1,0)    g(8n+4) = z(n), where z(0)=0 and z(n+1)=1.
```

These cases [split by parity three times](../shared/Support/Nour.lean#L55). Division and remainder by two, conditional choice and truncated subtraction give [primitive recursiveness](Submission/Pair.lean#L23).

[Banach’s simpler proof](https://doi.org/10.4064/fm-25-1-5-6) (1935, pp. 5–6) instead uses `B² ∘ Aⁱ ∘ B ∘ A` for `i ≥ 1`. In that alternative specialization, `A(n)=2n+1` and `B ∘ A` doubles. The pair checked here uses Sierpiński’s original construction.

## 2. Recover adequacy by composition

The [common first step](Submission/Pair.lean#L37) is `t(n) = g(f³(n)) = 2n+1`. Applying `g` immediately, after one doubling, or after two doublings gives three different operations:

```text
g(t(n))       = g(2n+1) = n+1
g(f(t(n)))    = g(4n+2) = max(n−1,0)
g(f(f(t(n)))) = g(8n+4) = z(n)
```

[Compose representers](Submission/Represent.lean#L30) by `λx.H (K x)`. The last word returns `d₀` or `d₁`, not a boolean. These are distinct closed βη-normal terms, so [Böhm separation](../nour_bohm_separation/README.md) supplies a closed `B` sending them to `T` and `F`. [Postcomposing with `B`](Submission/Represent.lean#L36) gives the required zero test (Nour, §3 Lemma 1).

## 3. Construct the pair from adequacy

The converse only needs programs for this pair. Given successor `S`, predecessor `P` and zero test `Z`, [double](Submission/Represent.lean#L87) by self-application with the equation

```text
D x =β Z x d₀ (S (S (D (P x)))).
```

For a [parity split](Submission/Represent.lean#L111) of two functions `a,b`, start at `(n,m)=(input,0)`. Return `a(m)` if `n=0` and `b(m)` if `n=1`. Otherwise recurse on `(n−2,m+1)`, preserving `2m+n`. Test `x` before using `P x`, and test `P x` before using `P (P x)`. The `4n+2` output also uses a [guarded predecessor](Submission/Represent.lean#L43), `λx.Z x d₀ (P x)`. No step requires any behavior of `P d₀`.

## Proof and verification

The pinned judge **ACCEPTED** both theorems in the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, Lean default and NanoDa all passed. The imported [Böhm proof](Submission/Bohm.lean) is byte-identical to the [separately checked module](../nour_bohm_separation/Submission/Bohm.lean). From the repository root:

```sh
ws=targets/open-type-theory/nour_two_function_counterexample
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 76efeb053471cbb399fe608d2c8c1f2656d1a6e77f0e5a7fe202d973b1e72b5c "$ws"
```

The trusted definitions [distinguish β-normality from η-normality](../shared/Support/Nour.lean#L120) and [verify Barendregt’s example](../shared/Support/Nour.lean#L137). No claim of novelty is made; the application should be checked with Nour first.
