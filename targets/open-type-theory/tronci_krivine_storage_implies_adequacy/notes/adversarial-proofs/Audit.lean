import Submission
import Lean

#print axioms tronci_krivine_storage_implies_adequacy
#print axioms Tronci.Machine.KRead.reader
#print axioms Tronci.Machine.KRead.project
#print axioms Tronci.Machine.KRead.passes
#print axioms Tronci.Machine.KRead.normalize
#print axioms Tronci.exists_krivine_not_proper_church
#print axioms Tronci.church_numeralSystem
#print axioms Tronci.not_krivine_passThrough

open Lean in
run_cmd do
  let env ← getEnv
  let mut all : NameSet := {}
  let mut mods : NameSet := {}
  let mut axioms : NameSet := {}
  let mut unsafeNames : NameSet := {}
  for (name, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless (`Submission).isPrefixOf mod || (`Support).isPrefixOf mod do continue
    all := all.insert name
    mods := mods.insert mod
    if ci.isUnsafe then unsafeNames := unsafeNames.insert name
    for ax in ← collectAxioms name do axioms := axioms.insert ax
  let mut trans : NameSet := {}
  let mut usedMods : NameSet := {}
  let mut todo : List Name := [``tronci_krivine_storage_implies_adequacy]
  repeat
    let name::rest := todo | break
    todo := rest
    if trans.contains name then continue
    trans := trans.insert name
    let some ci := env.find? name | continue
    for n in ci.getUsedConstantsAsSet do todo := n :: todo
    if all.contains name then
      let some i := env.getModuleIdxFor? name | continue
      usedMods := usedMods.insert env.header.moduleNames[i.toNat]!
  logInfo m!"workspace modules: {mods.toList.length}; declarations: {all.toList.length}; unsafe: {unsafeNames.toList}; axioms: {axioms.toList}"
  logInfo m!"unused modules: {mods.toList.filter fun n => !usedMods.contains n}"
  logInfo m!"reachable workspace declarations: {(trans.toList.filter all.contains).length}; unsafe dependencies: {unsafeNames.toList.filter trans.contains}"
  logInfo m!"directly reachable workspace axioms: {(trans.toList.filter fun n => match env.find? n with | some (.axiomInfo _) => true | _ => false)}"
  for n in [``Tronci.IsNumeralSystem.zeroTest, ``Tronci.IsNumeralSystem.successor, ``Tronci.Machine.KRead.reader, ``Tronci.Machine.KRead.passes, ``Tronci.Machine.KRead.normalize, ``Tronci.Machine.KRead.project, ``Tronci.Machine.Meter.two, ``Tronci.Machine.Meter.reader, ``Tronci.Machine.equalityFor, ``Tronci.IsStorageOperator, ``Tronci.Machine.search, ``Tronci.IsKrivineStorageOperator, ``Tronci.Krivine.churchStore_krivine, ``Tronci.Machine.close₂, ``Tronci.Machine.veq] do
    logInfo m!"{n}: {trans.contains n}"
