import Submission
import Lean.Util.CollectAxioms

open Tronci StatmanBarendregt

section
set_option pp.fullNames true
set_option pp.notation false
set_option pp.explicit true
#print sb_delta_implies_storage
#print Tronci.IsNormalFamily
#print StatmanBarendregt.LambdaEnumerable
#print StatmanBarendregt.IsEnumerator
#print Tronci.IsDiscriminator
#print Tronci.HasStorageOperator
#print Tronci.IsStorageOperator
#print Tronci.Conv
#print Tronci.HeadRed
#print Tronci.HeadStep
#print Tronci.SpineStep
#print StatmanBarendregt.Bridge
#check @FirstHit.firstHit
#check @Tronci.Krivine.churchStore_expands_proper
#check @Tronci.isStorageOperator_iff
#check @StatmanBarendregt.bridge_steps
#check @StatmanBarendregt.storage_from_firstHit
end

#print storage_from_firstHit
#print bridge_steps
#print Krivine.churchStore_expands_proper
#print isStorageOperator_iff
#print axioms sb_delta_implies_storage
#print axioms FirstHit.firstHit
#print axioms FirstHit.H_unfold
#print axioms FirstHit.G_step
#print axioms FirstHit.θ_self
#print axioms FirstHit.cs_succ
#print axioms FirstHit.B_T
#print axioms FirstHit.B_F
#print axioms isEnumerator_iff
#print axioms discriminator_iff
#print axioms IsNormalFamily.conv_iff
#print axioms Conv.join
#print axioms not_conv_T_F
#print axioms flip_c
#print axioms flip_church
#print axioms storage_from_firstHit
#print axioms Bridge_closed
#print axioms bridge_steps
#print axioms Krivine.churchStore_expands_proper
#print axioms church_successor
#print axioms isStorageOperator_iff
#print axioms Term.exists_fresh
#print axioms HeadRed.subst
#print axioms headStep_iff
#print axioms HeadRed.output_unique

-- Inspect the private dependencies directly as well as via the public closures above.
open Lean in
run_cmd do
  for (modName, decl) in [
      (`Support.TronciKrivine, `Tronci.Krivine.Std.of_conv),
      (`Support.TronciKrivine, `Tronci.Krivine.accumulate),
      (`Support.TronciKrivine, `Tronci.Krivine.read_church),
      (`Submission.StorageBridge, `StatmanBarendregt.bridge_eq1),
      (`Submission.StorageBridge, `StatmanBarendregt.bridge_eq2),
      (`Submission.StorageBridge, `StatmanBarendregt.bridge_eq3)] do
    let name := mkPrivateNameCore modName decl
    let info ← getConstInfo name
    logInfo m!"{decl} : {info.type}\naxioms: {← collectAxioms name}"
