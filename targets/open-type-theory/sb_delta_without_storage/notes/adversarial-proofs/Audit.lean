import Submission

-- Inspect the actual declaration and vocabulary; no proof here is used by Checks.
open Tronci Tronci.Term Tronci.EtaStorage StatmanBarendregt SBDelta SBDelta.Tagged

set_option pp.all true in
#check @sb_delta_without_storage
set_option pp.fullNames true in
#print sb_delta_without_storage
#print Tronci.Term
#print Tronci.Term.Fresh
#print Tronci.Term.Closed
#print Tronci.Term.Normal
#print Tronci.Term.inst
#print Tronci.Term.single
#print Tronci.Term.up
#print Tronci.Beta
#print Tronci.Conv
#print Tronci.SpineStep
#print Tronci.HeadStep
#print Tronci.HeadRed
#print Tronci.T
#print Tronci.F
#print Tronci.IsNormalFamily
#print Tronci.IsDiscriminator
#print Tronci.HasStorageOperator
#print Tronci.IsStorageOperator
#print StatmanBarendregt.betaRange
#print StatmanBarendregt.c
#print Tronci.EtaStorage.StoresAt
#print Tronci.EtaStorage.Marked
#print SBDelta.Tagged.pair
#print SBDelta.Tagged.row
#print SBDelta.Tagged.payload
#print SBDelta.Tagged.delta
#print SBDelta.eqNum
#synth Countable Term
#print instCountableTerm_submission
#print axioms instCountableTerm_submission
#check @exists_surjective_nat
#check @Classical.skolem
#check @isStorageOperator_iff
#check @StatmanBarendregt.discriminator_iff
#check @HeadRed.output_unique
#check @Queries.steps_of_head
#check @Marked.ren
#check @Marked.sub
#check @Marked.inst
#check @Marked.step
#check @Marked.replay
#check @Marked.collapse
#check @Marked.output
#check @conv_of_stores
#check @missed
#check @family
#check @discriminator
#check @eqNum_conv

#print axioms sb_delta_without_storage
#print axioms exists_surjective_nat
#print axioms Classical.skolem
#print axioms isStorageOperator_iff
#print axioms HeadRed.subst
#print axioms HeadRed.output_unique
#print axioms HeadStep.deterministic
#print axioms headStep_iff
#print axioms Conv.join
#print axioms Conv.eq_of_normal
#print axioms not_conv_T_F
#print axioms StatmanBarendregt.discriminator_iff
#print axioms StatmanBarendregt.c_conv_iff
#print axioms Queries.no_lam
#print axioms Queries.steps_of_head
#print axioms Marked.ren
#print axioms Marked.sub
#print axioms Marked.inst
#print axioms Marked.step
#print axioms Marked.replay
#print axioms Marked.collapse
#print axioms Marked.output
#print axioms conv_of_stores
#print axioms missed
#print axioms SBDelta.Tagged.closed
#print axioms SBDelta.Tagged.normal
#print axioms SBDelta.Tagged.delta_conv
#print axioms family
#print axioms project
#print axioms discriminator
#print axioms cPred_conv
#print axioms monus
#print axioms cZ_conv
#print axioms leNum_conv
#print axioms eqNum_conv
