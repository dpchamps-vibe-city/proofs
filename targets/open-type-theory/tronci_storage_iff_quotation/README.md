# Proper storage is equivalent to uniform quotation

**A closed β-normal family admits proper storage exactly when it admits uniform quotation of its normal representatives.** The [Lean proof](Submission.lean) constructs a witness in each direction, including for open presentations.

```lean
theorem tronci_storage_iff_quotation :
    ∀ d : Nat → Term, IsNormalFamily d → (HasStorageOperator d ↔ ∃ Q, IsQuoter d Q)
```

[Proper storage](Support/Tronci.lean) requires a fixed closed payload per index, delivered untouched to a fresh observer by head reduction. [Uniform quotation](Support/TronciQuote.lean) requires conversion to the Church-encoded de Bruijn tree of the normal representative, not of the presentation or the stored payload. This equivalence is a project extension of [Nour’s proper storage definition, §3.1](https://arxiv.org/html/0905.0574#S3.SS1). Neither construction uses injectivity, a successor or an enumeration.

## 1. Read and normalize the stored syntax

[Reader.lean](Submission/Reader.lean) uses two head traces to recover the binary tree code of the fixed closed payload. Since that payload need not be normal, [Normalize.lean](Submission/Normalize.lean) iterates complete developments until the code stabilizes. The proof shows that this search reaches the given normal form for these inputs; stability on arbitrary terms would not suffice. [Recode.lean](Submission/Recode.lean) builds the specified Church tree, and [Quoter.lean](Submission/Quoter.lean) composes these programs into one closed quoter.

## 2. Traverse the quoted tree in continuation-passing style

[Environment.lean](Submission/Environment.lean) represents each tree by a closed environment program. [StoreTree.lean](Submission/StoreTree.lean) exposes the quoted constructor by spine reduction and runs its handler. The handlers build programs for variables, applications and abstractions, delivering subprograms by continuation rather than leaving the input in a lazy argument. At the end the observer receives the same closed program applied to a fixed environment on every convertible presentation; that payload converts to the original normal term.

## Proof and verification

The pinned judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, Lean default and NanoDa passed. From the repository root:

```sh
ws=targets/open-type-theory/tronci_storage_iff_quotation
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect d6cae7b0e4056deb117199283e3a5be8fe3674c1307d72235df7dd2915450171 "$ws"
```

See the [detailed proof and sanity checks](../notes/tronci.md#extension-c-proper-storage-iff-uniform-quotation) and the [independent review of the earlier source snapshot](first-independent-review.md).
