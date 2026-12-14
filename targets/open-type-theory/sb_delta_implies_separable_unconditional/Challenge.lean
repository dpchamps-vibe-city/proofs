import Support.StatmanBarendregt

/-!
OPEN as a project question, not a literature open problem. Positive direction:
Does one Church discriminator on a normal family suffice to assign distinct Church
numerals, without assuming a λ-enumerator? The opposite is `sb_delta_without_separation`.

Statman–Barendregt (2005), Theorem 20 (iii) ⇒ (v), assumes an infinite V-set.
`sb_delta_implies_separable` uses the λ-enumerator of Lemma 11 to find the first
match. The converse `sb_separable_implies_delta` needs no enumerator. Remark 8(ii)
shows that every finite subset of the projections is separable but the whole set is not.

Related: S. Ronchi Della Rocca, *Discriminability of infinite sets of terms in the
D∞-models of the λ-calculus*, CAAP '81, LNCS 112, pp. 350–364. Only the two-page
preview (pp. 350–351) has been read; it distinguishes complete discriminability from
uniformity. We use β-conversion as in Statman–Barendregt, Defs. 6 and 17(iii).
-/

open Tronci StatmanBarendregt

theorem sb_delta_implies_separable_unconditional :
    ∀ d : Nat → Term, IsNormalFamily d → (∃ Δ, IsDiscriminator d Δ) → Separable d := by
  sorry
