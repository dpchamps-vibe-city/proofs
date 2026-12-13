import Submission

-- The actual target, binders and terms, as distinct from the review proofs.
set_option pp.fullNames true
set_option pp.explicit true
set_option pp.notation false
#print sb_delta_implies_separable
#print Tronci.Term
#print Tronci.Term.Closed
#print Tronci.Term.Normal
#print Tronci.Beta
#print Tronci.Conv
#print Tronci.T
#print Tronci.F
#print Tronci.IsNormalFamily
#print Tronci.IsDiscriminator
#print StatmanBarendregt.c
#print StatmanBarendregt.betaRange
#print StatmanBarendregt.LambdaEnumerable
#print StatmanBarendregt.IsEnumerator
#print StatmanBarendregt.Separable
#print StatmanBarendregt.IsSeparator
#print FirstHit.B
#print FirstHit.cs
#print FirstHit.θ
#print FirstHit.G
#print FirstHit.H
#print FirstHit.D
#check @Tronci.IsNormalFamily.conv_iff
#check @Tronci.isDiscriminator_iff
#check @StatmanBarendregt.discriminator_iff
#check @StatmanBarendregt.isEnumerator_iff
#check @StatmanBarendregt.isSeparator_iff
#check @FirstHit.firstHit
set_option pp.explicit false in
set_option pp.notation true in
#print FirstHit.firstHit

#print axioms sb_delta_implies_separable
#print axioms FirstHit.firstHit
#print axioms FirstHit.H_unfold
#print axioms FirstHit.G_step
#print axioms FirstHit.D_closed
#print axioms FirstHit.θ_self
#print axioms FirstHit.cs_succ
#print axioms FirstHit.B_T
#print axioms FirstHit.B_F
#print axioms Nat.find_spec
#print axioms Nat.find_min
#print axioms Tronci.Conv.map
#print axioms Tronci.Conv.join
#print axioms Tronci.Conv.eq_of_normal
#print axioms Tronci.not_conv_T_F
#print axioms Tronci.IsNormalFamily.conv_iff
#print axioms Tronci.isDiscriminator_iff
#print axioms StatmanBarendregt.c_conv_iff
#print axioms StatmanBarendregt.c_iter
#print axioms StatmanBarendregt.discriminator_iff
#print axioms StatmanBarendregt.isEnumerator_iff
#print axioms StatmanBarendregt.isSeparator_iff
