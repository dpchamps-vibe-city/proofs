import Submission

open Tronci Tronci.Machine StatmanBarendregt

section
set_option pp.fullNames true
set_option pp.explicit true
set_option pp.notation false
#print sb_enumeration_without_delta
#print IsNumeralSystem
#print IsSuccessor
#print IsZeroTest
#print LambdaEnumerable
#print IsEnumerator
#print IsDiscriminator
#print Conv
#print Term.Normal
#print Term.Closed
#print IsStorageOperator
#print IsAdequate
#print IsPredecessor
#check @discriminator_iff
#check @isEnumerator_iff
#check @Nour.system
#check @Nour.no_test
#check @FirstHit.firstHit
#check @storage_from_firstHit
#check @Meter.reader
#check @equalityFor
#check @Machine.search
end

#print axioms sb_enumeration_without_delta
#print axioms IsNumeralSystem.lambdaEnumerable
#print axioms tronci_nonadequate_numeral_system
#print axioms Nour.system
#print axioms Nour.not_adequate
#print axioms Nour.no_test
#print axioms Queries.StdRed.to_var
#print axioms Conv.eq_of_normal
#print axioms isEnumerator_iff
#print axioms discriminator_iff
#print axioms sb_delta_implies_storage
#print axioms FirstHit.firstHit
#print axioms storage_from_firstHit
#print axioms Krivine.churchStore_expands_proper
#print axioms isStorageOperator_iff
#print axioms tronci_storage_implies_adequacy
#print axioms Machine.search
#print axioms equalityFor
#print axioms close₂
#print axioms Quote.equal
#print axioms Meter.reader
#print axioms Meter.bound_first
#print axioms Meter.two
#print axioms Meter.simulation
#print axioms Meter.gate
#print axioms Meter.search
#print axioms Window.Family.extractor
#print axioms Window.extract_scoped
