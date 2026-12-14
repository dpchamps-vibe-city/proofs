# λ-enumeration without Church’s δ

**There is a numeral system with a λ-enumerator but no Church discriminator.** The [submission](Submission.lean) imports the [shared proof](Submission/EnumerationWithoutDelta.lean).

```lean
theorem sb_enumeration_without_delta :
    ∃ d : Nat → Term, IsNumeralSystem d ∧ LambdaEnumerable d ∧ ¬ (∃ Δ, IsDiscriminator d Δ)
```

This is a project consequence about Nour numeral systems: the terms have a successor and a zero test, not necessarily a predecessor. These are not assumed to be *adequate* numeral systems in the sense of Statman–Barendregt, Def. 9. `LambdaEnumerable` and `IsDiscriminator` use [Lemma 11 and Def. 17(iii)](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf), via the [trusted bridges](Support/StatmanBarendregt.lean) to the β-closure of the range.

## 1. Enumerate a system with no predecessor

Take the [judged nonadequate numeral system](../tronci_nonadequate_numeral_system/README.md). For any numeral system, `IsNumeralSystem.lambdaEnumerable` uses `λn. n S d₀`. Applying it to the step-first Church numeral `cₖ` computes `Sᵏ d₀ =β dₖ`; no predecessor or zero test is used in the enumeration.

## 2. A δ would give a predecessor

The [δ-to-storage theorem](../sb_delta_implies_storage/README.md) would use that enumerator and a hypothetical δ to construct proper storage. [Storage implies adequacy](../tronci_storage_implies_adequacy/README.md) then gives a predecessor, contradicting the choice of system.

## Proof and verification

The pinned judge **ACCEPTED** the submission on 2026-12-14 UTC: comparison with [the fixed statement](Challenge.lean), permitted axioms, Lean and NanoDa all passed. From the repository root:

```bash
bash targets/judge.sh --expect 02bc97d2a06a85174e56542b6765e4b6eefd170890de8fb94a7e2530035cd6a5 targets/open-type-theory/sb_enumeration_without_delta
```
