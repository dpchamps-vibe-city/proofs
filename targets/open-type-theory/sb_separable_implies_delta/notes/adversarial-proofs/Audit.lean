import Submission

-- Inspection only: no proof from this file is used in Checks.lean.
set_option pp.fullNames true
set_option pp.explicit true
set_option pp.notation false
#print Tronci.Term
#print Tronci.Term.Fresh
#print Tronci.Term.Closed
#print Tronci.Term.inst
#print Tronci.Beta
#print Tronci.Conv
#print Relation.EqvGen
#print Tronci.Term.Normal
#print Tronci.T
#print Tronci.F
#print Tronci.IsNormalFamily
#print StatmanBarendregt.betaRange
#print StatmanBarendregt.c
#print StatmanBarendregt.IsSeparator
#print StatmanBarendregt.Separable
#print StatmanBarendregt.IsEnumerator
#print Tronci.IsDiscriminator
#check @StatmanBarendregt.isSeparator_iff
#check @StatmanBarendregt.discriminator_iff
#print SBDelta.cG
#print SBDelta.cK
#print SBDelta.cI
#print SBDelta.cPred
#print SBDelta.cZ
#print SBDelta.eqNum
#check @SBDelta.applyVar
#check @SBDelta.combo
#check @SBDelta.cPred_conv
#check @SBDelta.monus
#check @SBDelta.cZ_conv
#check @SBDelta.leNum_conv
#check @SBDelta.eqNum_conv
#check @sb_separable_implies_delta
set_option pp.explicit false
#print sb_separable_implies_delta

#print axioms Tronci.Term.inst_shift
#print axioms Tronci.Conv.map
#print axioms Tronci.Conv.join
#print axioms Tronci.Conv.eq_of_normal
#print axioms Tronci.not_conv_T_F
#print axioms Tronci.IsNormalFamily.conv_iff
#print axioms StatmanBarendregt.c_iter
#print axioms StatmanBarendregt.c_conv_iff
#print axioms StatmanBarendregt.isSeparator_iff
#print axioms Tronci.isDiscriminator_iff
#print axioms StatmanBarendregt.discriminator_iff
#print axioms SBDelta.descendI
#print axioms SBDelta.descendF
#print axioms SBDelta.applyVar
#print axioms SBDelta.combo
#print axioms SBDelta.cPred_conv
#print axioms SBDelta.monus
#print axioms SBDelta.iter_lamF_T
#print axioms SBDelta.cZ_conv
#print axioms SBDelta.boolTrue
#print axioms SBDelta.boolFalse
#print axioms SBDelta.leNum_conv
#print axioms SBDelta.eqNum_closed
#print axioms SBDelta.eqNum_conv
#print axioms sb_separable_implies_delta
