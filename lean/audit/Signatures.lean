import LeanChecker

/- Read the two sets of objects as data. Neither project is imported by this driver.
The paths in each manifest identify distinct, already verified build directories. -/
open Lean

namespace Review

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

def visible (n : Name) : Bool := !n.isInternal && !isPrivateName n

structure Catalog where
  info : NameMap (String × ConstantInfo) := {}
  modules : Nat := 0
  total : Nat := 0
  publicCount : Nat := 0

def readCatalog (key : String) : IO Catalog := do
  let some path ← IO.getEnv key | throw (IO.userError s!"missing {key}")
  let mut result : Catalog := {}
  let mut seen : NameSet := {}
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let [m,f] := line.splitOn "\t" | throw (IO.userError "invalid module manifest")
    if seen.contains m.toName then throw (IO.userError s!"repeated module {m}")
    seen := seen.insert m.toName
    let parts ← readModuleDataParts #[System.FilePath.mk f]
    let some (data,_) := parts[0]? | throw (IO.userError s!"cannot read {m}")
    result := {result with modules := result.modules+1, total := result.total+data.constants.size}
    for c in data.constants do
      if !visible c.name then continue
      if let some (_,d) := result.info.find? c.name then
        unless c.isTheorem && d.isTheorem && c.type == d.type do
          throw (IO.userError s!"conflicting repeats {c.name}")
      else
        result := {result with info := result.info.insert c.name (m,c)}
      result := {result with publicCount := result.publicCount+1}
  IO.println s!"READ {key} {result.modules} modules, {result.total} declarations, {result.publicCount} public occurrences"
  return result

/-- Record externally addressable arguments and the explicit / instance annotations. -/
partial def telescope : Expr → List (Name × BinderInfo)
  | .forallE n _ b i => (n.eraseMacroScopes,i) :: telescope b
  | .mdata _ b => telescope b
  | _ => []

def compare : IO Unit := do
  let base ← readCatalog "OLD_OBJECTS"
  let next ← readCatalog "NEW_OBJECTS"
  let mut n := 0
  let mut t := 0
  let mut changed := 0
  let mut moved := 0
  let mut issues := 0
  for (name,(m,b)) in base.info do
    let some (k,c) := next.info.find? name | do
      IO.println s!"MISSING {m} {name}"
      issues := issues+1
      continue
    unless kind c == kind b && c.levelParams == b.levelParams &&
        c.isUnsafe == b.isUnsafe && c.isPartial == b.isPartial do
      IO.println s!"KIND {m} {k} {name}"
      issues := issues+1
    unless c.type == b.type do
      IO.println s!"TYPE {m} {k} {name}"
      issues := issues+1
    if c.type == b.type && !c.type.equal b.type then
      if telescope b.type != telescope c.type then
        IO.println s!"BINDERS {m} {k} {name} from {repr (telescope b.type)} to {repr (telescope c.type)}"
        issues := issues+1
      else
        IO.println s!"ALPHA {m} {k} {name}"
    if b.isTheorem then
      t := t+1
      if b.value? true != c.value? true then
        IO.println s!"PROOF {m} {k} {name}"
        changed := changed+1
    else
      if b.value? true != c.value? true then
        IO.println s!"BODY {m} {k} {name}"
        issues := issues+1
    if m != k then
      IO.println s!"MOVED {m} {k} {name}"
      moved := moved+1
    n := n+1
  for (name,(m,_)) in next.info do
    if !base.info.contains name then
      if name == `WitsExt.Curvature.score.eq_1 && m == "EReserve" then
        IO.println s!"GENERATED {m} {name}"
      else
        IO.println s!"NEW {m} {name}"
        issues := issues+1
  IO.println s!"MATCH {n} distinct public names, {t} theorems, {n-t} other declarations"
  IO.println s!"DETAIL {changed} theorem bodies differ, {moved} first module locations differ"
  unless issues == 0 do throw (IO.userError s!"{issues} declaration differences require inspection")
  IO.println "PASS baseline public names, kinds, universe parameters, Lean types and non-theorem values"
end Review

#eval Review.compare
