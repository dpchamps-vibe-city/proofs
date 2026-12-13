# Separability implies a Church discriminator

**Every separable closed β-normal family has a Church discriminator, with no enumeration hypothesis.** The [Lean proof](Submission.lean) compares the two Church labels assigned by the separator.

```lean
theorem sb_separable_implies_delta :
    ∀ d : Nat → Term, IsNormalFamily d → Separable d → ∃ Δ, IsDiscriminator d Δ
```

The [trusted definitions](Support/StatmanBarendregt.lean) require one closed separator `D` with `D dₙ =β c (label n)` for an injective label. The label need not preserve the supplied order or exhaust the naturals. One closed discriminator must return `T` for equal classes and `F` for different ones, a condition transferred from representatives to the β-closure among closed terms by `discriminator_iff`. This is the normal-family calibration of [Statman–Barendregt (2005), Theorem 20 (v) ⇒ (iii)](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf). The comparator is built and proved here; the proof does not use the paper’s RE assumption or equivalence.

## 1. Compare Church numerals by two truncated differences

[Delta.lean](Submission/Delta.lean) builds a predecessor `P` on the paper’s step-first numerals. It returns `c 0` at zero and `c n` at `c (n+1)`; iterating it `b` times on `c a` computes `c (a - b)` with truncated subtraction. The zero test `cZ = λn. n (λ_.F) T` therefore turns `b P a` into the test `a ≤ b`.

With `A = cZ (b P a)` and `B = cZ (a P b)`, the [equality test](Submission/Delta.lean) has body `A B A`. If `A` is true it returns `B`; if `A` is false it returns false. Thus it returns true exactly when both comparisons hold.

## 2. Compare the separator’s labels

[The final proof](Submission.lean) wraps the closed comparator around `D`:

```text
Δ = λm n. eqNum (D m) (D n).
```

On representatives, congruence lets the comparator use the Church labels. They are equal exactly when the indices are equal, by injectivity. The program never inspects the given indices or searches an enumeration.

## Proof and verification

The pinned judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, Lean default and NanoDa passed. From the repository root:

```sh
ws=targets/open-type-theory/sb_separable_implies_delta
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect a708f764e6fa63a1c1933139d8ef639e2b814a54beb20195075509214af17bff "$ws"
```

See [research notes](notes/research.md), the [canonical comparator module](../shared/Proofs/Tronci/Submission/Delta.lean), and the [independent review](independent-review.md), which tests sparse labels and a non-λ-enumerable family.
