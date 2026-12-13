# Proper storage implies a Church discriminator

**Proper storage on a normal family yields one closed Church discriminator for it.** The [Lean proof](Submission.lean) needs no successor, zero test, or λ-enumeration of the family.

```lean
theorem tronci_storage_implies_discriminator :
    ∀ d : Nat → Term, IsNormalFamily d → HasStorageOperator d → ∃ Δ, IsDiscriminator d Δ
```

[Proper storage](Support/Tronci.lean) in [Nour’s sense, §3.1](https://arxiv.org/html/0905.0574#S3.SS1) delivers a fixed closed payload by head reduction for every convertible presentation, including open ones. [The discriminator](Support/TronciQuote.lean) returns `T` on equal β-classes and `F` on unequal ones. This is a project extension using [Statman–Barendregt’s Def. 17(iii)](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf), not an application of their equivalence for RE sets.

## 1. Read the fixed payload of the storage operator

[Reader.lean](Submission/Reader.lean) constructs a closed-code reader from the operator. It uses two head traces, on a tagged input and on the stored representative: the latter bounds the stack width needed to read the former. The [width search](Submission/MeterReplay.lean) finds a sufficient width without receiving a bound as input. The [sliding reader](Submission/Window.lean) then recovers the syntax of the closed payload, which need not itself be normal.

## 2. Compare the payload codes

[Equality.lean](Submission/Equality.lean) compares the two binary tree codes with a λ-term. Equal indices give the same payload. Conversely, equal codes identify the payload syntax, so the representatives are convertible, hence equal by normality and injectivity. [Discriminator.lean](Submission/Discriminator.lean) packages the closed test, chosen uniformly from the storage operator before the family.

## Proof and verification

The pinned judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, Lean default and NanoDa passed. From the repository root:

```sh
ws=targets/open-type-theory/tronci_storage_implies_discriminator
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect aaa53d7e0c5ae4cc09b399f39dcb429c9026f4c587e28f278a6f0558318adf69 "$ws"
```

See the [detailed reader proof and sanity checks](../notes/tronci.md#extension-a-storage-implies-a-church-discriminator) and the [independent review of the earlier source snapshot](first-independent-review.md).
