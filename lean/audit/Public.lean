import LiveReview
import Lean.Util.CollectAxioms

/- Reproducible public-name inventory and dependency report. The lightweight hashes
   below are only regression markers. Signatures.lean compares the expressions. -/
open Lean Elab Command
set_option maxHeartbeats 1800000000
set_option maxRecDepth 45000

run_cmd do
  let some input ← IO.getEnv "REPLAY_MODULES" | throwError "missing audited modules"
  let names := (input.splitOn " ").map String.toName
  let some dest ← IO.getEnv "PUBLIC_TABLE" | throwError "missing output file"
  let file ← IO.FS.Handle.mk dest .write
  let env ← getEnv
  let mut mods : NameSet := {}
  for n in names do mods := mods.insert n
  let mut hit : Nat := 0
  let mut seen : NameSet := {}
  let mut n : Nat := 0
  let mut nt : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if !mods.contains m then continue
    hit := hit+1
    for c in env.header.moduleData[i]!.constants do
      if c.name.isInternal || isPrivateName c.name || seen.contains c.name then continue
      seen := seen.insert c.name
      n := n+1
      if c.isTheorem then nt := nt+1
      let mut ax : Array String := #[]
      for a in (← Lean.collectAxioms c.name) do
        unless #[``propext,``Classical.choice,``Quot.sound].contains a do
          throwError "unexpected dependency {a} for {c.name}"
        ax := ax.push a.toString
      let cat := if c.isTheorem then "theorem" else "other"
      let val := if c.isTheorem then "-" else toString (hash (c.value? true))
      let list := String.intercalate "," (ax.qsort (· < ·)).toList
      file.putStrLn s!"{c.name}\t{cat}\t{hash c.levelParams}\t{hash c.type}\t{val}\t{list}\t{m}"
  unless hit == names.length do throwError "loaded {hit} of {names.length}"
  logInfo m!"PASS {hit} modules, {n} distinct public names including {nt} theorems"
