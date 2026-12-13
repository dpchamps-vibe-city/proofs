# Adequate enumeration implies separability

**An adequate enumeration of a closed β-normal family gives a separator for that family.** The [Lean proof](Submission.lean) labels each element by its position in the adequate order, not its supplied index.

```lean
theorem sb_adequate_implies_separable :
    ∀ d : Nat → Term, IsNormalFamily d → HasAdequateEnumeration d → Separable d
```

In [the trusted definitions](Support/StatmanBarendregt.lean), adequacy means the β-closure among closed terms of `d` equals that of `e k = Sᵏ O`, with closed witnesses `O, S, P, Z` for generation, predecessor and zero test. Separation requires one closed term returning `c (label n)` on `dₙ`, with `label` injective and `c k = λf x. fᵏ x`. The proof is the normal-family calibration of [Statman–Barendregt (2005), Theorem 20 (i) ⇒ (v)](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf), using equation (1) of their proof. It mechanizes the counter rather than citing its existence; it does not assume a separate enumeration or formalize the paper’s RE correspondence.

## 1. Count down in the adequate order

[CountDown.lean](Submission/CountDown.lean) constructs a closed fixed-point counter with the equation

```text
H x =β Z x (c 0) (cSuc (H (P x))).
```

At `e 0`, the Church boolean `T` discards the recursive branch, so no behavior of `P (e 0)` is needed. At `e (k+1)`, `F` selects that branch and `P (e (k+1)) =β e k`. The induction `counter_conv` gives `H (e k) =β c k` for all `k`.

## 2. Transport the counter to the given family

[The submission](Submission.lean) chooses `label n` with `dₙ =β e (label n)` by coverage. Equal labels would put the corresponding representatives in the same β-class, hence give equal indices by normality and injectivity. Congruence now gives `H dₙ =β c (label n)`. The chosen label is used in the proof, not supplied to `H` at runtime.

## Proof and verification

The pinned judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, Lean default and NanoDa passed. From the repository root:

```sh
ws=targets/open-type-theory/sb_adequate_implies_separable
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 968433a1cff4c198a6739fc9072f7994ef6939f677c29c6b8b98d1a262dfc37c "$ws"
```

See [research notes](notes/research.md), the [canonical counter module](../shared/Proofs/Tronci/Submission/CountDown.lean), and the [independent review](independent-review.md), which tests reordered families and a predecessor that diverges at zero.
