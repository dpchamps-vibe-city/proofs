import Submission

-- Separate from Checks.lean: this part *does* import the submitted solution.
set_option pp.fullNames true
set_option pp.explicit true
set_option pp.notation false
#print sb_classification
#print SBComplete.classification
#print Tronci.IsNormalFamily
#print Tronci.IsNumeralSystem
#print Tronci.HasStorageOperator
#print Tronci.HasKrivineStorageOperator
#print StatmanBarendregt.Separable
#print StatmanBarendregt.LambdaEnumerable
#print Tronci.IsStorageOperator
#print Tronci.IsKrivineStorageOperator
#print Tronci.IsQuoter
#print StatmanBarendregt.IsSeparator
#print Tronci.IsDiscriminator
#print StatmanBarendregt.IsEnumerator
#print StatmanBarendregt.HasAdequateEnumeration
#print Tronci.IsAdequate
#print Tronci.IsPredecessor
#print Tronci.IsSuccessor
#print Tronci.IsZeroTest
#print Tronci.Conv
#print Tronci.HeadRed
#print StatmanBarendregt.betaRange
#check @Tronci.Machine.KRead.reader
#check @Tronci.Machine.Meter.reader
#check @Tronci.Machine.close₁
#check @Tronci.Machine.equalityFor
#check @SBProfiles.delta_left
#check @SBProfiles.enumerable_right
#check @SBComplete.profiles

#print axioms sb_classification
#print axioms SBComplete.classification
#print axioms SBComplete.profiles
#print axioms SBComplete.neither
#print axioms SBProfiles.union_normal
#print axioms SBProfiles.delta_left
#print axioms SBProfiles.enumerable_right
#print axioms Tronci.Conv.join
#print axioms Tronci.headStep_iff
#print axioms Tronci.church_numeralSystem
#print axioms Tronci.exists_krivine_not_proper_church
#print axioms StatmanBarendregt.church_adequate
#print axioms Tronci.isStorageOperator_iff
#print axioms Tronci.isKrivineStorageOperator_iff
#print axioms Tronci.syntaxCode_conv_iff
#print axioms StatmanBarendregt.discriminator_iff
#print axioms StatmanBarendregt.isSeparator_iff
#print axioms StatmanBarendregt.isEnumerator_iff
#print axioms StatmanBarendregt.hasAdequateEnumeration_iff
#print axioms StatmanBarendregt.HasAdequateEnumeration.lambdaEnumerable
#print axioms sb_storage_equivalences
#print axioms Tronci.Machine.close₁
#print axioms Tronci.Machine.KRead.reader
#print axioms Tronci.Machine.KRead.project
#print axioms Tronci.Machine.KRead.Twin.mask
#print axioms Tronci.Machine.KRead.Mask.preserves
#print axioms Tronci.Machine.KRead.passes
#print axioms Tronci.Machine.KRead.Safe.erase
#print axioms Tronci.Machine.Meter.peak
#print axioms Tronci.Machine.Meter.gate
#print axioms Tronci.Machine.Meter.search
#print axioms Tronci.Machine.Window.Family.extractor
#print axioms Tronci.Machine.KRead.extract_part
#print axioms Tronci.Machine.KRead.normalize
#print axioms Tronci.Machine.Tree.recode_eq
#print axioms Tronci.Storage.storage_of_quoter
#print axioms Tronci.Storage.body_run
#print axioms Tronci.Storage.payload_conv
#print axioms sb_quotation_implies_separable
#print axioms sb_separable_implies_delta
#print axioms SBDelta.eqNum_conv
#print axioms sb_delta_implies_storage
#print axioms FirstHit.firstHit
#print axioms StatmanBarendregt.storage_from_firstHit
#print axioms Tronci.Krivine.churchStore_expands_proper
#print axioms sb_adequate_implies_separable
#print axioms SbCounter.counter_conv
#print axioms sb_separable_implies_adequate
#print axioms SBEnum.ranked
#print axioms SBEnum.Ranked.skip
#print axioms tronci_storage_implies_adequacy
#print axioms tronci_adequacy_implies_storage
#print axioms tronci_storage_successor_implies_full_adequacy
#print axioms Tronci.Machine.Meter.reader
#print axioms Tronci.Machine.equalityFor
#print axioms Tronci.Machine.search
#print axioms Tronci.Storage.store_run
#print axioms sb_separable_without_storage
#print axioms SBDelta.Tagged.missed
#print axioms Tronci.EtaStorage.Marked.output
#print axioms sb_delta_without_separation
#print axioms SBHandshake.diagonal
#print axioms SBInterlock.impossible
#print axioms SBInterlock.stable
#print axioms SBInterlock.wrong_body
#print axioms SBInterlock.blindAll
#print axioms Tronci.Guards.inseparable
#print axioms Tronci.Guards.Checkpoint.limit
#print axioms sb_storage_without_enumeration
#print axioms sb_enumeration_without_delta
#print axioms Tronci.Nour.no_test
#print axioms Tronci.Nour.not_adequate
#print axioms Tronci.IsNumeralSystem.lambdaEnumerable
