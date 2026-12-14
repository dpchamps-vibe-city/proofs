import Support.StatmanBarendregt

/-!
KNOWN project result (CATALOGUE.md, roadmap item 6): the six possible profiles of
proper storage, separability, Church δ and λ-enumerability, in that order. Unlike
Statman–Barendregt (2005), Theorem 20, we do not assume λ-enumerability (Lemma 11).

Left to right, the implication clauses of `sb_classification` give `s → p`, `p → δ`
and `e → δ → s`. Right to left, those implications determine the remaining bits of
each witness's profile:
* `1111`: Church numerals (`church_hasStorageOperator`, `church_enumerable`).
* `0001`: `sb_enumeration_without_delta`.
* `1110`: `sb_storage_without_enumeration`.
* `0110`: `sb_separable_without_storage`.
* `0010`: `sb_delta_without_separation`.

Only `0000` needs a new construction. Tag and interleave `a` from
`sb_enumeration_without_delta` and `b` from `sb_storage_without_enumeration` using
Def. 1(v) pairs: `u₂ₙ = ⟨T, aₙ⟩`, `u₂ₙ₊₁ = ⟨F, bₙ⟩`. A discriminator Δ for `u`
would give `λx y. Δ ⟨T, x⟩ ⟨T, y⟩` for `a`. An enumerator E for `u` would give
`λk. E k (λt y. t b₀ y)` for `b`, since `IsEnumerator` allows repeats.

For numeral systems, adequacy is in the given order (Nour 1997, §3.1).
`tronci_adequacy_implies_storage` gives storage, hence separability and then δ
by `sb_classification`.
Conversely, `Tronci.IsNumeralSystem.lambdaEnumerable` supplies the enumerator for
`sb_delta_implies_storage`, then `tronci_storage_implies_adequacy` gives adequacy.
-/

open Tronci StatmanBarendregt

theorem sb_profiles :
    (∀ s p δ e : Prop,
      (∃ d : Nat → Term, IsNormalFamily d ∧ (HasStorageOperator d ↔ s) ∧
        (Separable d ↔ p) ∧ ((∃ Δ, IsDiscriminator d Δ) ↔ δ) ∧ (LambdaEnumerable d ↔ e)) ↔
      ((s → p) ∧ (p → δ) ∧ (e → δ → s))) ∧
    (∀ d : Nat → Term, IsNumeralSystem d → (IsAdequate d ↔ ∃ Δ, IsDiscriminator d Δ)) := by
  sorry
