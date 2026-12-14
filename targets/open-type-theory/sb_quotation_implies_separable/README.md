# Uniform quotation implies separability

**A normal family with a uniform quoter has a separator, without a λ-enumerator.** The [Lean proof](Submission.lean) folds the quoted syntax tree into an injective Church numeral label.

```lean
theorem sb_quotation_implies_separable :
    ∀ d : Nat → Term, IsNormalFamily d → (∃ Q, IsQuoter d Q) → Separable d
```

[Uniform quotation](Support/TronciQuote.lean#L184) means one closed `Q` returns, up to β-conversion, the Church-encoded de Bruijn tree of `dₙ` on every presentation `θ =β dₙ`. [Separation](Support/StatmanBarendregt.lean#L146) requires one closed `D` assigning distinct Church numerals to distinct representatives, not necessarily returning the supplied indices. This is a project extension of [proper storage ⇔ uniform quotation](../tronci_storage_iff_quotation/README.md) using [Statman–Barendregt’s Def. 6](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf), not an implication stated in their Theorem 20. The numeric encoding and its λ-term implementation are both mechanized here.

## 1. Encode syntax injectively in the naturals

[The tree code](Submission/QuotationImpliesSeparable.lean#L91) separates constructors by their residue modulo three:

```text
code(var i)   = 3i
code(lam t)   = 3 code(t) + 1
code(app s t) = 3 pair(code(s), code(t)) + 2
pair(a,b)     = 2ᵃ (2b+1).
```

[Pairing is injective](Submission/QuotationImpliesSeparable.lean#L80): cancel common factors of two, and unequal exponents would equate an odd number with an even one. After the exponents agree, cancellation recovers the odd part. A structural induction then proves injectivity of `code`.

## 2. Fold the quoted tree with Church-arithmetic handlers

[Church addition and doubling](Submission/QuotationImpliesSeparable.lean#L128) implement the tag arithmetic. [The pairing handler](Submission/QuotationImpliesSeparable.lean#L235) starts at `2b+1` and uses the Church numeral for `a` to double it `a` times. The three closed handlers implement the variable, abstraction and application equations. [The fold theorem](Submission/QuotationImpliesSeparable.lean#L373) reduces applying a syntax code to the three handlers to a simultaneous substitution in its body, then structural induction gives the base-first Church numeral for `code(t)`.

## 3. Run the fold on the quoter’s output

[The separator](Submission/QuotationImpliesSeparable.lean#L412) consists of `Q`, the three handlers and `flipArgs`, which converts the fold result to the paper’s step-first numeral. Thus `D dₙ =β c (code(dₙ))`. The labels are injective by the tree-code theorem and distinctness of the family. No program converting the supplied indices into terms is used.

## Proof and verification

The pinned judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, Lean default and NanoDa passed. From the repository root:

```sh
ws=targets/open-type-theory/sb_quotation_implies_separable
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 755a070d45eb2b03ae9408ee076a753ee9f33de6783262570ba33bda116c50af "$ws"
```

See the [research notes](notes/research.md) and the [independent review](independent-review.md), which verifies a left inverse for the numeric encoding and tests a quotable family with no λ-enumerator and no λ-term returning its supplied indices.
