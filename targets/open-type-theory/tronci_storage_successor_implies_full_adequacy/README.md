# Proper storage and successor give full adequacy in the given order

**A normal family with proper storage and a successor admits both a predecessor and a zero test in its original order.** The [Lean proof](Submission.lean) needs neither a supplied zero test nor a reindexing.

```lean
theorem tronci_storage_successor_implies_full_adequacy :
    ∀ d : Nat → Term, IsNormalFamily d → (∃ S, IsSuccessor d S) → HasStorageOperator d →
      ∃ P Z, IsPredecessor d P ∧ IsZeroTest d Z
```

The [trusted operations](Support/Tronci.lean) are closed λ-terms with the prescribed β-equations on the given sequence. A predecessor is constrained only at positive inputs. This is a project extension of [Nour’s proper storage setting, §3.1](https://arxiv.org/html/0905.0574#S3.SS1); [Statman–Barendregt’s Def. 9](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf) gives the related set-level adequacy notion. Here the supplied successor fixes the order.

## 1. Extract a discriminator and specialize it at zero

[Discriminator.lean](Submission/Discriminator.lean) obtains `Δ` by reading and comparing the fixed closed payloads of the proper storage operator. As in the [discriminator proof](../tronci_storage_implies_discriminator/README.md), this construction needs no zero test on the inputs. The closed term `Z = Δ d₀` tests exactly the first class.

## 2. Find the predecessor by searching with the supplied successor

[Predecessor.lean](Submission/Predecessor.lean) uses the search from [Equality.lean](Submission/Equality.lean), with the fixed-point equation

```text
L x y =β Δ (S x) y x (L (S x) y).
```

Start at `x = d₀`. On input `y = dₙ₊₁`, the test fails for `x = dₖ` with `k < n`. It succeeds at `x = dₙ` and returns `x` without evaluating the recursive branch. The proof uses the indices to count unfoldings; the program sees only the terms and the successor. No equation is needed for `P d₀`.

## Proof and verification

The pinned judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, Lean default and NanoDa passed. From the repository root:

```sh
ws=targets/open-type-theory/tronci_storage_successor_implies_full_adequacy
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 5f9e73dcddb7de91d9f2d89d666848bfe50f37e979976c7077dc9a99fba7dd0f "$ws"
```

See the [detailed proof and sanity checks](../notes/tronci.md#extension-b-successor-and-proper-storage-imply-full-adequacy) and the [independent review of the earlier source snapshot](first-independent-review.md).
