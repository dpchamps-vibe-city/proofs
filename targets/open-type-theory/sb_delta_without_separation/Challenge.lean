import Support.StatmanBarendregt

/-!
OPEN as a project question, not a literature open problem. Negative direction:
Can one Church discriminator test equality on a normal family for which no closed
term assigns distinct Church numerals?
The opposite is `sb_delta_implies_separable_unconditional`.

Statman–Barendregt (2005), Theorem 20 (iii) ⇒ (v), assumes an infinite V-set.
`sb_delta_implies_separable` needs the λ-enumerator of Lemma 11, so a counterexample
cannot have one. The converse `sb_separable_implies_delta` needs no enumerator.
The projections of Remark 8(ii) are not separable, but are λ-enumerable, so they
cannot have the required discriminator.

Related: S. Ronchi Della Rocca, *Discriminability of infinite sets of terms in the
D∞-models of the λ-calculus*, CAAP '81, LNCS 112, pp. 350–364. Only the two-page
preview (pp. 350–351) has been read; it distinguishes complete discriminability from
uniformity. We use β-conversion as in Statman–Barendregt, Defs. 6 and 17(iii).
-/

open Tronci StatmanBarendregt

theorem sb_delta_without_separation :
    ∃ d : Nat → Term, IsNormalFamily d ∧ (∃ Δ, IsDiscriminator d Δ) ∧ ¬ Separable d := by
  sorry
