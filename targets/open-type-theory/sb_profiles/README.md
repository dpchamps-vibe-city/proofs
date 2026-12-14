# Six profiles of storage, separability, discrimination and enumeration

**The only realizable profiles of proper storage, separability, Church δ and λ-enumerability are `0000`, `0001`, `0010`, `0110`, `1110` and `1111`; for numeral systems, δ is equivalent to adequacy in the given order.**

The judge checks the single declaration `sb_profiles`, imported by [Submission.lean](Submission.lean) from [Profiles.lean](Submission/Profiles.lean#L48):

```lean
theorem sb_profiles :
    (∀ s p δ e : Prop,
      (∃ d : Nat → Term, IsNormalFamily d ∧ (HasStorageOperator d ↔ s) ∧
        (Separable d ↔ p) ∧ ((∃ Δ, IsDiscriminator d Δ) ↔ δ) ∧ (LambdaEnumerable d ↔ e)) ↔
      ((s → p) ∧ (p → δ) ∧ (e → δ → s))) ∧
    (∀ d : Nat → Term, IsNumeralSystem d → (IsAdequate d ↔ ∃ Δ, IsDiscriminator d Δ))
```

## Definitions and scope

A [normal family](Support/TronciQuote.lean#L46) is an injective sequence of closed β-normal terms. No program computing `n ↦ dₙ` is assumed. Write `cₖ = λf x.fᵏ x`. Each bit records whether a closed program exists:

| Bit | Requirement |
|---|---|
| `s` | [Proper storage](Support/Tronci.lean#L164): for each `n` fix a closed `τₙ =β dₙ`. For **every** presentation `θ =β dₙ`, even open, `O θ f` head-reduces to `f τₙ` for fresh `f`. |
| `p` | [Separation](Support/StatmanBarendregt.lean#L145): assign distinct Church labels, not necessarily the given indices. |
| `δ` | [Church discrimination](Support/TronciQuote.lean#L65): one term returns `T` on equal indices and `F` otherwise, modulo β. |
| `e` | [λ-enumeration](Support/StatmanBarendregt.lean#L178): the outputs `E cₖ` cover exactly the family's β-classes. Repeats and reordering are allowed. |

[Statman–Barendregt (2005), Theorem 20](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L414) equates [separability](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L140) and [Church discrimination](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L378) for infinite, recursively enumerable, β-closed sets of combinators. Here we take the [closed β-range](Support/StatmanBarendregt.lean#L57) of a normal family and treat the λ-term side of [Lemma 11](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L237) as a bit, not a hypothesis. The six-profile result extends the project's [classification](../sb_classification/README.md). The equivalence with recursive enumerability on codes and the paper's Ershov-morphism clauses are cited, not mechanized or used as premises.

## 1. Exclude the other ten profiles

[Classification.lean](Submission/Classification.lean) proves `s → p`, `p → δ` and `e ∧ δ → s`. Storage permits [quotation](Submission/StorageEquivalences.lean) of normal forms, which can be [coded by distinct numbers](Submission/QuotationImpliesSeparable.lean). [Comparing labels](Submission/SeparableImpliesDelta.lean) gives δ. With an enumerator, [search for the first matching output](Submission/DeltaImpliesStorage.lean) instead: store that index as a Church numeral and apply the enumerator to its fixed representative.

Thus the first three bits can only be `000`, `001`, `011` or `111`. In the two middle cases enumeration would force storage, so their last bit must be zero. The proof transports these implications through the four biconditionals in the statement.

## 2. Realize five profiles from existing families

| Profile | Witness and decisive properties |
|---|---|
| `1111` | Church numerals have [proper storage](Submission/Church.lean) and [an enumerator](Support/StatmanBarendregt.lean#L272). |
| `1110` | A [diagonal Church subfamily](Submission/StorageWithoutEnumeration.lean) inherits storage but defeats every enumerator. |
| `0110` | [Tagged terms](Submission/SeparableWithoutStorage.lean) expose distinct numerical labels while their payloads defeat storage. |
| `0010` | [Lock–key pairs](Submission/DeltaWithoutSeparation.lean) admit a common discriminator but defeat every separator. |
| `0001` | [A nonadequate numeral system](Submission/EnumerationWithoutDelta.lean) is enumerable by its successor but has no discriminator. |

In each row Step 1 forces the remaining bits. The witnesses are separate existential choices, not operations assumed on an arbitrary family.

## 3. Combine the two obstructions for `0000`

Let `a` be the `0001` family and `b` the `1110` family. Using [Definition 1(v)](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L37), put

```text
⟨t,x⟩ = λz.z t x       u₂ₙ = ⟨T,aₙ⟩       u₂ₙ₊₁ = ⟨F,bₙ⟩.
```

[TaggedUnion.lean](Submission/TaggedUnion.lean) proves three facts:

1. `union_normal`: the pair body has a variable at its head and normal arguments. The tags distinguish the two sides even if the payloads overlap, and each side is injective.
2. `delta_left`: a discriminator `Δ` for `u` would give `λx y. Δ ⟨T,x⟩ ⟨T,y⟩` for `a`, since `2m = 2n` iff `m = n`.
3. `enumerable_right`: an enumerator `E` for `u` would give `λk. E k (λt y. t b₀ y)` for `b`. Every left output becomes `b₀`; every right output retains its payload. Thus there is no extraneous output, and each `bₙ` still occurs wherever the original enumerator produced `u₂ₙ₊₁`.

Consequently `u` has neither δ nor enumeration. Lack of δ rules out separation and storage as well. [Profiles.lean](Submission/Profiles.lean) chooses between these six witnesses by cases on the requested propositions.

## 4. Keep the supplied order for numeral systems

In [Nour (1997), §3.1](../sources/nour-arxiv-0905.0574.txt#L240) a [numeral system](Support/Tronci.lean#L143) already has successor `S` and a zero test. `IsAdequate` asks for a predecessor on positive indices, with no condition at zero. This is not adequacy after a permutation.

[`SBProfiles.adequate_iff_delta`](Submission/Profiles.lean#L38) uses the project's [given-order equivalence](Submission/Classification.lean) between adequacy and storage. From storage one gets δ by Step 1. Conversely, [iteration](Submission/EnumerationWithoutDelta.lean) gives the enumerator `λk.k S d₀`, so δ implies storage and hence adequacy in the original order.

## Proof and verification

[Challenge.lean](Challenge.lean) · [Submission.lean](Submission.lean) · [Research notes](notes/research.md)

On 2026-12-14 UTC the pinned judge **ACCEPTED** `sb_profiles`. Statement comparison, the permitted-axiom check (`propext`, `Quot.sound`, `Classical.choice`), the Lean default kernel and NanoDa all passed. From the repository root:

```sh
ws=targets/open-type-theory/sb_profiles
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect d9c6736dc3e8f35e796798d28cf2096f1bd594da0e864f48d550d34f3bb8c618 "$ws"
```
