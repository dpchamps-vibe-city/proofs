# Adequacy implies storage

**Every numeral system with a closed predecessor has a storage operator.** This is [Nour’s Theorem 8 (1997, §3.1)](https://arxiv.org/html/0905.0574#S3.SS1) for the pure untyped λ-calculus. Lean and NanoDa both accepted the [proof](Submission.lean).

```lean
theorem tronci_adequacy_implies_storage :
    ∀ d : Nat → Term, IsNumeralSystem d → IsAdequate d → HasStorageOperator d
```

A [storage operator](../shared/Support/Tronci.lean#L164) must deliver the **same closed term** for every way of presenting a given numeral. For example, on any input β-equivalent to `d₂`, our operator passes `S (S d₀)` to the continuation. Returning the input itself would not suffice, even if it were β-equivalent to that result.

This is the known direction of the equivalence. [Tronci’s conjecture](../tronci_storage_implies_adequacy/README.md) asks for the converse: can a storage operator be used to construct a predecessor?

## 1. Count down to a Church index

Nour’s proof builds the stored term during the recursive countdown. This proof separates the work into two steps: compute the index as a Church numeral, then use that index to build the stored term.

Let `S`, `Z`, `P` be the closed successor, zero test and predecessor. Use self-application to define a single closed counter `C` satisfying

```text
C x =β Z x (church 0) (churchSucc (C (P x))).
```

If `θ =β dₙ`, then `C θ =β church n` by induction. At zero the test discards the recursive call, so no behavior of `P d₀` is assumed. At a positive index, `P θ` presents the previous numeral. This part uses only β-conversion.

## 2. Build the fixed payload by head reduction

The [Church reader](Submission/Church.lean) upgrades that conversion to **exact head reduction**. For closed `S` and `z`, define `J = λk y. k (S y)` and `store = λt f. t f J z`. For any `t =β church n`, [weak-head factorization](Submission/Standard.lean) exposes the two binders, then the body one constructor at a time. With the base replaced by `f` and the iterator by `J`, each exposed iterator moves a copy of `S` onto the accumulator, without evaluating it. The base hands the accumulator to `f`. Thus `store t f ≻ f (Sⁿ z)` for every presentation, including open ones.

Taking `z = d₀`, the operator `λx. store (C x)` delivers exactly the same closed syntax `Sⁿ d₀` for every `θ =β dₙ`. The trusted `IsSuccessor.iter` proves that this syntax is convertible to `dₙ`.

## Review checks

- [Attack 6](../tronci_storage_implies_adequacy/first-independent-review.md#attack-6-is-the-theorem-vacuous): `Tronci.church_hasStorageOperator` specializes the reader to `churchSucc` and `church 0`, **without using a predecessor**. `Tronci.storage_nonvacuous` combines this with `church_numeralSystem`. The general implication alone would not supply an instance.
- [Attack 5](../tronci_storage_implies_adequacy/first-independent-review.md#attack-5-does-the-lean-statement-say-what-the-paper-says): [`Tronci.isStorageOperator_iff_closed`](../tronci_storage_implies_adequacy/ClosedOnly.lean) proves that restricting the test to closed inputs is equivalent for closed data. It keeps the same operator and the same fixed closed representatives.

These checks adapt the temporary Lean proofs from the [second review](../tronci_storage_implies_adequacy/second-independent-review.md). `Submission/Church.lean` and `Submission/Standard.lean` are synced physical copies of the [canonical Tronci modules](../shared/Proofs/Tronci/Submission/), since each judgment builds from its own workspace. The trusted definitions and root `Submission.lean` are unchanged; the [post-cleanup pinned judge run](../notes/tronci.md#shared-proof-modules-and-post-cleanup-verification) accepted the synced sources.

## Proof and verification

On 2026-12-13 UTC the pinned judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean). The converse was judged separately. A separate clean build combining the two submissions also passed statement comparison, axiom checks, Lean and NanoDa for the equivalence, `church_hasStorageOperator`, `storage_nonvacuous` and `isStorageOperator_iff_closed`. Only `propext`, `Classical.choice` and `Quot.sound` were used. The combined check joined the two theorems as follows:

```lean
theorem tronci_iff (d : Nat → Term) (hd : IsNumeralSystem d) :
    HasStorageOperator d ↔ IsAdequate d :=
  ⟨tronci_storage_implies_adequacy d hd, tronci_adequacy_implies_storage d hd⟩
```

From the repository root:

```sh
base=targets/open-type-theory
bash targets/judge.sh --expect 302d901271d11d3e7d0cf4d97d667b4e762ec49e390bf6d47ef0c747332c9049 "$base/tronci_adequacy_implies_storage"
bash targets/lean.sh "$base/tronci_adequacy_implies_storage" Submission/Church.lean
bash targets/lean.sh "$base/tronci_storage_implies_adequacy" ClosedOnly.lean
```

The pinned judge checks the general theorem. The two Lean commands check the supplementary results separately.
