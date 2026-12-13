import Submission
import Checks

-- Inspect the elaborated declarations, not a copy of the theorem statement.
section
set_option pp.fullNames true
set_option pp.explicit true
set_option pp.notation false
#print Tronci.Term
#print Tronci.Term.Closed
#print Tronci.Term.Normal
#print Tronci.Term.inst
#print Tronci.Beta
#print Relation.EqvGen
#print Tronci.Conv
#print Tronci.IsNormalFamily
#print Tronci.IsPredecessor
#print Tronci.IsZeroTest
#print Tronci.iter
#print Tronci.T
#print Tronci.F
#print StatmanBarendregt.c
#print StatmanBarendregt.betaRange
#print StatmanBarendregt.HasAdequateEnumeration
#print StatmanBarendregt.IsSeparator
#print StatmanBarendregt.Separable
#print SbCounter.aSuc
#print SbCounter.yInner
#print SbCounter.yComb
#print SbCounter.core
#print SbCounter.counter
#check @SbCounter.yFixed
#check @SbCounter.run
#check @SbCounter.counter_conv
#check @sb_adequate_implies_separable
end

#print SbCounter.counter_conv
#print sb_adequate_implies_separable
#print axioms Tronci.Term.inst_shift
#print axioms Tronci.Conv.map
#print axioms Tronci.Conv.join
#print axioms Tronci.IsNormalFamily.conv_iff
#print axioms StatmanBarendregt.c_iter
#print axioms StatmanBarendregt.c_conv_iff
#print axioms StatmanBarendregt.isSeparator_iff
#print axioms StatmanBarendregt.betaRange_eq_iff
#print axioms StatmanBarendregt.index_unique
#print axioms StatmanBarendregt.HasAdequateEnumeration.lambdaEnumerable
#print axioms SbCounter.aSuc_conv
#print axioms SbCounter.yFixed
#print axioms SbCounter.counter_closed
#print axioms SbCounter.run
#print axioms SbCounter.ite_true
#print axioms SbCounter.ite_false
#print axioms SbCounter.underLeftApp
#print axioms SbCounter.counter_conv
#print axioms sb_adequate_implies_separable

-- Application of the submitted equation (1), NOT independent evidence for it.
-- Take e = iter S O and V = betaRange e for the set form of (i) → (v),
-- including the non-normalizable example AdequacyReview.outsideNormalScope.
open Tronci

theorem AdequacyReview.onCoveredSet {e : Nat → Term} {P Z : Term} {V : Term → Prop}
    (hp : IsPredecessor e P) (hz : IsZeroTest e Z)
    (cover : ∀ M, V M → ∃ i, Conv M (e i)) :
    ∃ D : Term, D.Closed ∧ (∀ M, V M → ∃ n, Conv (D ⬝ M) (StatmanBarendregt.c n)) ∧
      ∀ M N, V M → V N → (Conv (D ⬝ M) (D ⬝ N) ↔ Conv M N) :=
  ⟨SbCounter.counter P Z,
    AdequacyReview.defSix (l := id) cover (SbCounter.counter_closed hp.1 hz.1)
      Function.injective_id (SbCounter.counter_conv hp hz)⟩

#print axioms AdequacyReview.onCoveredSet
