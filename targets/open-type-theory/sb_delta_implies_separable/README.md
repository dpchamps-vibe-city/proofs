# A Church discriminator and λ-enumeration imply separability

**A normal family with a Church discriminator and a λ-enumerator is separable, even if the enumeration repeats entries.** The [Lean proof](Submission.lean) uses the first matching enumeration index as the Church label.

```lean
theorem sb_delta_implies_separable :
    ∀ d : Nat → Term, IsNormalFamily d → LambdaEnumerable d →
      (∃ Δ, IsDiscriminator d Δ) → Separable d
```

In [the trusted definitions](Support/StatmanBarendregt.lean), a λ-enumeration is one closed `E` whose outputs `E (c k)` cover the β-classes of the closed β-normal family `d`, with no extraneous classes. The closed discriminator `Δ` returns `T` on equal classes and `F` on different classes. A separator returns Church numerals with injective labels. The proof mechanizes the normal-family case of [Statman–Barendregt (2005), Theorem 20 (iii) ⇒ (v), equation (5)](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf), using the λ-term side of Lemma 11, not the correspondence with RE sets on codes or Ershov morphisms.

## 1. Search for the first matching class

[FirstHit.lean](Submission/FirstHit.lean) uses Turing’s fixed-point combinator to implement the following equation, where `cs` is Church successor:

```text
H m y =β (Δ (E y) m) y (H m (cs y))
D m   =  H m (c 0).
```

For each `dₙ`, coverage gives a least `k` with `E (c k) =β dₙ`. At `k` the test selects `c k`; at smaller indices the test selects the next call. Induction backwards from the first hit verifies the output at `c 0`. Neither the least index nor a bound on it is passed to the program.

## 2. Use the matching witness to prove injectivity

[`FirstHit.firstHit`](Submission/FirstHit.lean) retains `E (c (label n)) =β dₙ` alongside `D dₙ =β c (label n)`. In [the final proof](Submission.lean), equal labels therefore give convertible representatives, so their indices are equal. The retained witness also lets [the storage extension](../sb_delta_implies_storage/README.md) reconstruct a term in the input’s class.

## Proof and verification

The pinned judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, Lean default and NanoDa passed. From the repository root:

```sh
ws=targets/open-type-theory/sb_delta_implies_separable
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 4524b6c52ba179d2e333e97385d24ffd12509c5e6bde59b6a46dcbb9e3bd10c2 "$ws"
```

See [research notes](notes/research.md), the [canonical first-hit module](../shared/Proofs/Tronci/Submission/FirstHit.lean), and the [independent review](independent-review.md), which tests repetitions, non-effective presentation order, and the polarity discrepancy in the paper’s printed equation (5).
