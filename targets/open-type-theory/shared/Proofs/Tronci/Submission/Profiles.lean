import Submission.Classification
import Submission.TaggedUnion

/-! # Exactly six profiles of storage, separation, discrimination and enumeration -/

open Tronci StatmanBarendregt

namespace SBProfiles

private theorem laws {d : Nat → Term} (hd : IsNormalFamily d) :
    (HasStorageOperator d → Separable d) ∧
    (Separable d → ∃ Δ, IsDiscriminator d Δ) ∧
    (LambdaEnumerable d → (∃ Δ, IsDiscriminator d Δ) → HasStorageOperator d) := by
  obtain ⟨_, _, sep, disc, store, _⟩ := sb_classification.1 d hd
  exact ⟨sep, disc, store⟩

/-- Profiles 1111 and 1110: storage does not determine enumerability. -/
private theorem with_storage (e : Prop) :
    ∃ d : Nat → Term, IsNormalFamily d ∧ HasStorageOperator d ∧ (LambdaEnumerable d ↔ e) := by
  by_cases he : e
  · exact ⟨church, church_normalFamily, church_hasStorageOperator, iff_of_true church_enumerable he⟩
  · obtain ⟨d, hd, hs, hn⟩ := sb_storage_without_enumeration
    exact ⟨d, hd, hs, iff_of_false hn he⟩

/-- Profiles 0001 and 0000. In the second case the two summands obstruct
respectively discrimination and enumeration. -/
private theorem without_delta (e : Prop) :
    ∃ d : Nat → Term, IsNormalFamily d ∧ ¬ (∃ Δ, IsDiscriminator d Δ) ∧
      (LambdaEnumerable d ↔ e) := by
  obtain ⟨a, ha, enum, noDelta⟩ := sb_enumeration_without_delta
  by_cases he : e
  · exact ⟨a, ha.normalFamily, noDelta, iff_of_true enum he⟩
  · obtain ⟨b, hb, _, noEnum⟩ := sb_storage_without_enumeration
    exact ⟨union a b, union_normal ha.normalFamily hb, mt (delta_left ha.normalFamily) noDelta,
      iff_of_false (mt (enumerable_right ha.normalFamily hb) noEnum) he⟩

/-- A numeral system already enumerates its own order by iteration. -/
theorem adequate_iff_delta {d : Nat → Term} (hd : IsNumeralSystem d) :
    IsAdequate d ↔ ∃ Δ, IsDiscriminator d Δ := by
  obtain ⟨sep, disc, store⟩ := laws hd.normalFamily
  exact (sb_classification.2.1 d hd).symm.trans
    ⟨fun h => disc (sep h), store hd.lambdaEnumerable⟩

end SBProfiles

open SBProfiles

theorem sb_profiles :
    (∀ s p δ e : Prop,
      (∃ d : Nat → Term, IsNormalFamily d ∧ (HasStorageOperator d ↔ s) ∧
        (Separable d ↔ p) ∧ ((∃ Δ, IsDiscriminator d Δ) ↔ δ) ∧ (LambdaEnumerable d ↔ e)) ↔
      ((s → p) ∧ (p → δ) ∧ (e → δ → s))) ∧
    (∀ d : Nat → Term, IsNumeralSystem d → (IsAdequate d ↔ ∃ Δ, IsDiscriminator d Δ)) := by
  refine ⟨fun s p δ e => ?_, fun _ hd => adequate_iff_delta hd⟩
  constructor
  · rintro ⟨d, hd, hs, hp, hδ, he⟩
    obtain ⟨sep, disc, store⟩ := laws hd
    exact ⟨fun h => hp.mp (sep (hs.mpr h)), fun h => hδ.mp (disc (hp.mpr h)),
      fun h k => hs.mp (store (he.mpr h) (hδ.mpr k))⟩
  rintro ⟨sp, pd, eds⟩
  by_cases hs : s
  · obtain ⟨d, hd, S, E⟩ := with_storage e
    obtain ⟨sep, disc, _⟩ := laws hd
    exact ⟨d, hd, iff_of_true S hs, iff_of_true (sep S) (sp hs),
      iff_of_true (disc (sep S)) (pd (sp hs)), E⟩
  by_cases hp : p
  · -- 0110: enumeration would recover storage from the discriminator.
    obtain ⟨d, hd, P, noS⟩ := sb_separable_without_storage
    obtain ⟨_, disc, store⟩ := laws hd
    exact ⟨d, hd, iff_of_false noS hs, iff_of_true P hp, iff_of_true (disc P) (pd hp),
      iff_of_false (fun h => noS (store h (disc P))) (fun h => hs (eds h (pd hp)))⟩
  by_cases hδ : δ
  · -- 0010: the same recovery would imply separation.
    obtain ⟨d, hd, D, noP⟩ := sb_delta_without_separation
    obtain ⟨sep, _, store⟩ := laws hd
    have noS := mt sep noP
    exact ⟨d, hd, iff_of_false noS hs, iff_of_false noP hp, iff_of_true D hδ,
      iff_of_false (fun h => noS (store h D)) (fun h => hs (eds h hδ))⟩
  · obtain ⟨d, hd, noD, E⟩ := without_delta e
    obtain ⟨sep, disc, _⟩ := laws hd
    have noP := mt disc noD
    exact ⟨d, hd, iff_of_false (mt sep noP) hs, iff_of_false noP hp, iff_of_false noD hδ, E⟩
