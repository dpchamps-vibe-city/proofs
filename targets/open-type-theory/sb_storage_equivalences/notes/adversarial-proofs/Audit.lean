import Submission
import Lean

/-! Inspect only the submission's imports, before the review-only modules are added. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut todo := [``sb_storage_equivalences]
  let mut seen : NameSet := {}
  repeat
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | continue
    for n in ci.getUsedConstantsAsSet do todo := n :: todo
  let mut modules : NameSet := {}
  let mut used : NameSet := {}
  let mut axioms : NameSet := {}
  for (name, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let md := env.header.moduleNames[i.toNat]!
    unless (`Support).isPrefixOf md || (`Submission).isPrefixOf md do continue
    modules := modules.insert md
    if let .axiomInfo _ := ci then throwError "workspace axiom: {name}"
    if seen.contains name then
      if ci.isUnsafe then throwError "reachable unsafe declaration: {name}"
      used := used.insert md
    for ax in ← collectAxioms name do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{name} depends on {ax}"
      axioms := axioms.insert ax
  -- The enumerator and proper-reader machinery belong to the review controls only.
  for md in [`Support.StatmanBarendregt, `Submission.MeterSim, `Submission.Reader, `Submission.Equality] do
    if modules.contains md then throwError "unexpected submission import: {md}"
  let some th := env.find? ``sb_storage_equivalences | unreachable!
  logInfo m!"Constants in theorem type: {th.type.getUsedConstants}"
  logInfo m!"Workspace modules: {modules.toList.length}; axioms: {axioms.toList}"
  logInfo m!"Modules outside the proof term: {modules.toList.filter fun m => !used.contains m}"
  for name in [``Tronci.Machine.KRead.reader, ``Tronci.Machine.KRead.project,
      ``Tronci.Machine.KRead.passes, ``Tronci.Machine.KRead.normalize,
      ``Tronci.Machine.Tree.recode_eq, ``Tronci.Machine.close₁,
      ``Tronci.Storage.storage_of_quoter, ``Tronci.IsStorageOperator.krivine,
      ``Tronci.isKrivineStorageOperator_iff, ``Tronci.IsNormalFamily.distinct,
      ``Tronci.IsNumeralSystem, ``Tronci.IsZeroTest, ``Tronci.IsPredecessor,
      ``Tronci.church_successor, ``Tronci.Machine.Meter.search, ``Tronci.Machine.KRead.discriminator] do
    logInfo m!"{name}: {seen.contains name}"
