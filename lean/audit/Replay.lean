import LeanChecker
/- Standalone verification. Only libraries external to the project are loaded
   into the initial environment. Every project theorem must be present in the
   resulting kernel, with the same type. -/
open Lean

#eval show IO Unit from do
  let some input ← IO.getEnv "REPLAY_MODULES" | throw (IO.userError "missing replay order")
  let names := (input.splitOn " ").map String.toName
  let mut deps : Array Import := #[]
  let mut groups : Array (Name × Array ConstantInfo) := #[]
  let mut seen : NameSet := ∅
  for name in names do
    if seen.contains name then throw (IO.userError s!"duplicate {name}")
    let path ← findOLean name
    if ← (OLeanLevel.server.adjustFileName path).pathExists then
      throw (IO.userError s!"unexpected split object {name}")
    let parts ← readModuleDataParts #[path]
    if hp : parts.size > 0 then
      let (data,_) := parts[0]
      for i in data.imports do
        if names.contains i.module then
          if !seen.contains i.module then throw (IO.userError s!"{name} needs {i.module} first")
        else if !deps.any (fun j => j.module == i.module) then
          deps := deps.push i
      groups := groups.push (name,data.constants)
      seen := seen.insert name
    else throw (IO.userError s!"missing data in {name}")
  let (_, st) ← importModulesCore deps |>.run
  let env ← finalizeImport st deps {} 0 false false (isModule := true)
  for n in names do
    if env.header.moduleNames.contains n then throw (IO.userError s!"preloaded project module {n}")
  IO.println s!"PASS starting with {deps.size} external imports, no project modules loaded"
  let mut kernel := env.toKernelEnv
  let mut count := 0
  let mut thms := 0
  let mut aux := 0
  for (name,cs) in groups do
    let mut news : Std.HashMap Name ConstantInfo := {}
    for c in cs do
      if let .axiomInfo _ := c then throw (IO.userError s!"project primitive {c.name}")
      if c.isUnsafe || c.isPartial then
        if c.isTheorem then throw (IO.userError s!"skipped theorem {c.name}")
        aux := aux+1
        IO.println s!"META {name} {c.name} unsafe={c.isUnsafe} partial={c.isPartial}"
      if c.isTheorem && (kernel.find? c.name).isSome then IO.println s!"DUPLICATE {name} {c.name}"
      news := news.insert c.name c
    kernel ← kernel.replay news
    for c in cs do
      if c.isTheorem then
        let some (.thmInfo th) := kernel.find? c.name | throw (IO.userError s!"missing theorem {c.name}")
        if th.type != c.type then throw (IO.userError s!"type mismatch {c.name}")
        thms := thms+1
    IO.println s!"PASS replay {name} {cs.size}"
    (← IO.getStdout).flush
    count := count+cs.size
  IO.println s!"PASS kernel replay {groups.size} modules, {count} declarations, {thms} theorems, {aux} non-theorem helpers skipped by Lean"
