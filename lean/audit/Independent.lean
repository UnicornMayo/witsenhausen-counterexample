import WitsenhausenComplete
import Lean.Util.FoldConsts

/- Run on the complete source set before changing imports. REPLAY_MODULES and
   OPTIONAL_MODULES are space-separated lists of module names. This inspects
   every stored project declaration, including private and generated ones.
   A separate clean build is needed to detect dependencies on tactics, notation
   and other elaboration extensions that can disappear from the final terms. -/
open Lean Elab Command
set_option maxHeartbeats 1800000000
set_option maxRecDepth 45000

run_cmd do
  let some input ← IO.getEnv "REPLAY_MODULES" | throwError "missing project module list"
  let some opt ← IO.getEnv "OPTIONAL_MODULES" | throwError "missing optional module list"
  let names := (input.splitOn " ").map String.toName
  let extras := (opt.splitOn " ").map String.toName
  let env ← getEnv
  let mut project : NameSet := {}
  let mut extra : NameSet := {}
  for m in names do project := project.insert m
  for m in extras do
    unless project.contains m do throwError "not in project {m}"
    extra := extra.insert m
  let mut optionalNames : NameSet := {}
  let mut hit : Nat := 0
  let mut more : Nat := 0
  let mut extraTotal : Nat := 0
  let mut thms : Nat := 0
  let mut visible : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if !project.contains m then continue
    hit := hit + 1
    if !extra.contains m then continue
    more := more + 1
    let cs := env.header.moduleData[i]!.constants
    for c in cs do
      optionalNames := optionalNames.insert c.name
      extraTotal := extraTotal + 1
      if c.isTheorem then
        thms := thms + 1
        unless c.name.isInternal || isPrivateName c.name do visible := visible + 1
    logInfo m!"OPTIONAL {m} {cs.size}"
  unless hit == names.length && more == extras.length do throwError "module lists incomplete"
  let mut kept : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if !project.contains m || extra.contains m then continue
    for c in env.header.moduleData[i]!.constants do
      kept := kept + 1
      if optionalNames.contains c.name then throwError "duplicate across groups, {m} {c.name}"
      for n in c.getUsedConstantsAsSet do
        if optionalNames.contains n then throwError "retained {m} {c.name} uses optional {n}"
  logInfo m!"PASS {hit} project modules, {kept + extraTotal} declarations"
  logInfo m!"PASS {more} optional modules, {extraTotal} declarations, {thms} theorems, {visible} visible theorems"
  logInfo m!"PASS {kept} retained declarations have no names or dependencies in the optional group"
