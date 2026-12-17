import LeanChecker
/- This inspection driver has no proof imports. It uses the same official
replayFromImports entry point as leanchecker, with an explicit module list. -/
open Lean
#eval show IO Unit from do
  let some input ← IO.getEnv "REPLAY_MODULES" | throw (IO.userError "missing module list")
  for s in input.splitOn " " do
    if s.isEmpty then throw (IO.userError "empty module name")
    replayFromImports s.toName
    IO.println s!"PASS replay {s}"
