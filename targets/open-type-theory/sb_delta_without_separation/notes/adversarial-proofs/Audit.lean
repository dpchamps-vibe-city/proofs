import Submission
import Lean

-- Inspection only, separate from the adversarial proofs.
set_option pp.fullNames true
set_option pp.explicit true in
#print sb_delta_without_separation
#print Tronci.Term
#print Tronci.Term.Closed
#print Tronci.Term.inst
#print Tronci.Term.up
#print Tronci.Term.single
#print Tronci.Beta
#print Tronci.Conv
#print Tronci.Term.Normal
#print Tronci.IsNormalFamily
#print Tronci.IsDiscriminator
#print Tronci.T
#print Tronci.F
#print StatmanBarendregt.c
#print StatmanBarendregt.betaRange
#print StatmanBarendregt.Separable
#print StatmanBarendregt.IsSeparator
#check @StatmanBarendregt.isSeparator_iff
#check @StatmanBarendregt.discriminator_iff
#print SBHandshake.Paints
#print SBHandshake.Fits
#print SBInterlock.Emits
#print Tronci.Guards.Answer
#print Tronci.Guards.Checkpoint.Result
#print Tronci.Guards.Checkpoint.Sync
#print Tronci.Guards.Checkpoint.Wall
#print Tronci.Guards.Bridge
#check @SBHandshake.diagonal
#check @SBInterlock.impossible
#check @SBInterlock.stable
#check @SBInterlock.blindAll
#check @Tronci.Guards.simulation
#check @Tronci.Guards.Checkpoint.simulate
#check @Tronci.Guards.Checkpoint.limit
#check @Tronci.Guards.inseparable

#print axioms sb_delta_without_separation
#print axioms SBHandshake.diagonal
#print axioms SBInterlock.impossible
#print axioms SBInterlock.stable
#print axioms SBInterlock.blindQ
#print axioms SBInterlock.blindD
#print axioms SBInterlock.blindAll
#print axioms SBInterlock.armed_normal
#print axioms SBInterlock.armed_closed
#print axioms SBInterlock.armed_sub
#print axioms SBInterlock.armed_app
#print axioms SBInterlock.wrong_body
#print axioms SBInterlock.right_body
#print axioms SBInterlock.via_base
#print axioms SBInterlock.via_armed
#print axioms SBInterlock.emitQ
#print axioms SBDelta.eqNum_conv
#print axioms Tronci.Guards.Checkpoint.limit
#print axioms Tronci.Guards.Checkpoint.simulate
#print axioms Tronci.Guards.Checkpoint.transfer
#print axioms Tronci.Guards.Checkpoint.fail_outer
#print axioms Tronci.Guards.Checkpoint.fail_inner
#print axioms Tronci.Guards.Checkpoint.aligned
#print axioms Tronci.Guards.inseparable
#print axioms Tronci.Guards.simulation
#print axioms Tronci.Guards.transfer
#print axioms Tronci.Guards.First.excess
#print axioms Tronci.Guards.First.deficit
#print axioms Tronci.Guards.aligned
#print axioms Tronci.Guards.Run.pull
#print axioms Tronci.Guards.mock_run
#print axioms Tronci.Guards.to_apps
#print axioms Tronci.Queries.StdRed.tail
#print axioms Tronci.Queries.StdRed.to_var
#print axioms Tronci.Queries.expose
#print axioms Tronci.Queries.arity_bound
#print axioms Tronci.Conv.join
#print axioms Tronci.not_conv_T_F
#print axioms Tronci.IsNormalFamily.conv_iff
#print axioms StatmanBarendregt.isSeparator_iff
#print axioms StatmanBarendregt.discriminator_iff
#print axioms StatmanBarendregt.c_conv_iff

-- Look up the internal names of the private helpers in the imported environment.
open Lean Elab Command in
run_cmd do
  for (modName, decl) in [(`Submission.HandshakeDiagonal, `SBHandshake.block),
      (`Submission.HandshakeDiagonal, `SBHandshake.Entry.check),
      (`Submission.HandshakeDiagonal, `SBHandshake.wrapRun),
      (`Submission.HandshakeDiagonal, `SBHandshake.Entry.normal),
      (`Submission.Blind, `SBInterlock.sameHead),
      (`Submission.Unpaintable, `SBInterlock.armedFits),
      (`Submission.LockRun, `SBInterlock.consume),
      (`Submission.LockRun, `SBInterlock.inner_ok),
      (`Submission.LockMiss, `SBInterlock.deck_get)] do
    let name := mkPrivateNameCore modName decl
    let info ← getConstInfo name
    logInfo m!"{name} : {info.type}\naxioms: {← collectAxioms name}"
