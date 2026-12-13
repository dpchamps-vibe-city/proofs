# A Church discriminator and λ-enumeration imply proper storage

**A Church discriminator and a λ-enumerator for a normal family suffice for proper storage on that family.** The [Lean proof](Submission.lean) constructs one closed operator that works even on open and non-normal presentations.

```lean
theorem sb_delta_implies_storage :
    ∀ d : Nat → Term, IsNormalFamily d → LambdaEnumerable d →
      (∃ Δ, IsDiscriminator d Δ) → HasStorageOperator d
```

The [enumeration and discriminator](Support/StatmanBarendregt.lean) refer to the β-classes of the closed β-normal family. The enumeration covers exactly those classes and may repeat entries; no operation on the given indices is supplied. [Proper storage](Support/Tronci.lean), in [Nour’s sense (1997), §3.1](https://arxiv.org/html/0905.0574#S3.SS1), requires a closed `O_d` and, for each `n`, one closed `τₙ =β dₙ` with `O_d θ f ≻ f τₙ` for every `θ =β dₙ` and fresh `f`. This is actual head reduction. The result is a project extension, not a theorem stated by [Statman–Barendregt (2005)](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf). Their first-hit idea is mechanized here; the RE correspondence in Lemma 11 is not.

## 1. Find a matching enumeration index

[FirstHit.lean](Submission/FirstHit.lean) implements the search from equation (5) of Theorem 20. It constructs one closed `D` with `D dₙ =β c (label n)` and `E (c (label n)) =β dₙ`. By congruence `D θ` is convertible to the same numeral for every presentation of `dₙ`; this step alone does not imply head reduction to a fixed payload.

## 2. Store the Church index and rebuild a closed payload

[StorageBridge.lean](Submission/StorageBridge.lean) uses the proper Church store `O` proved in [trusted support](Support/TronciKrivine.lean) and `flipArgs` to exchange numeral argument orders:

```text
O_d = λθ K. O (flipArgs (D θ)) (λu. K (E (flipArgs u))).
```

The first two head steps expose `O` with the converted index and the new continuation. At `k = label n`, the Church store hands its fixed closed representative `uₖ` to that continuation for every convertible index input. One more head step gives `K (E (flipArgs uₖ))`, leaving `τₙ = E (flipArgs uₖ)` unevaluated behind `K`. This term is closed and converts to `dₙ` by the matching witness. The [arbitrary-continuation equivalence](Support/Tronci.lean) justifies this trace for open presentations without changing what counts as head reduction. The converse [storage ⇒ discriminator](../tronci_storage_implies_discriminator/README.md) needs no enumeration.

## Proof and verification

The pinned judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, Lean default and NanoDa passed. From the repository root:

```sh
ws=targets/open-type-theory/sb_delta_implies_storage
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 744159e301f722e8faefb4fc981496d806e100aeaf3afdcd90b1f8f9c6408525 "$ws"
```

See [research notes](notes/research.md), the [canonical bridge module](../shared/Proofs/Tronci/Submission/StorageBridge.lean), and the [independent review](independent-review.md), which certifies matching head traces for closed canonical and open non-normal presentations.
