import WitsenhausenCore
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
open Lean Elab Command
set_option maxHeartbeats 1800000000
set_option maxRecDepth 45000
run_cmd do
  let some input ← IO.getEnv "REPLAY_MODULES" | throwError "missing audited modules"
  let names := (input.splitOn " ").map String.toName
  let env ← getEnv
  let mut mods : NameSet := {}
  for n in names do mods := mods.insert n
  let mut hit : Nat := 0
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut visible : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]!
    if !mods.contains name then continue
    hit := hit+1
    let symbols := env.header.moduleData[i]!.constants
    let mut nt : Nat := 0
    for c in symbols do
      if let .axiomInfo _ := c then throwError "project primitive {c.name} in {name}"
      if !c.isTheorem then continue
      nt := nt+1
      let axs ← Lean.collectAxioms c.name
      for ax in axs do
        unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
          throwError "unexpected dependency {ax} for {c.name} in {name}"
      if !c.name.isInternal && !isPrivateName c.name then
        visible := visible+1
        let mut direct : Array Name := #[]
        for n in c.getUsedConstantsAsSet do
          if let some j := env.getModuleIdxFor? n then
            if mods.contains env.header.moduleNames[j.toNat]! then direct := direct.push n
        logInfo m!"THEOREM {name} {c.name} {axs} {direct}"
    logInfo m!"MODULE {name} {symbols.size} {nt}"
    total := total+symbols.size
    thms := thms+nt
  unless hit == names.length do throwError "incomplete module list, loaded {hit} of {names.length}"
  logInfo m!"PASS {hit} project modules, {total} declarations, {thms} theorem declarations, {visible} externally named theorems"
  logInfo "PASS no project axioms, all theorem dependencies within propext, Classical.choice, Quot.sound"
