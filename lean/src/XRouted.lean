import XBinarySpecialize
import EEndContinuation
import XMidGaussian
import EReserve
import XCoverage
import XFinite
import XShiftType
import VerifiedABCDE
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/-! Reprove the public statements with new proof terms at selected sites.
Only theorem bodies change. Every new declaration goes through Lean's
kernel, leaving the original declarations available for comparison. -/

open Lean Elab Command
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

run_cmd do
  let e ← getEnv
  let pairs := #[
    (``AppendixA.site_type1_strong, ``WitsExt.Site.type_one_old),
    (``AppendixA.Site.local_cost, ``WitsExt.Site.local_cost),
    (``AppendixA.price_joint, ``WitsExt.Site.price_joint),
    (``AppendixA.clipped_joint, ``WitsExt.Site.clipped_joint),
    (``AppendixE.End.Centered.binary_end, ``WitsExt.Binary.centered380),
    (``AppendixE.End.Ref.actual_reference, ``WitsExt.Continuation.numerical_actual),
    (``AppendixE.Rank.reserve, ``WitsExt.Curvature.fixed_reserve),
    (``AppendixE.pair_test, ``WitsExt.Chart.pair_test),
    (``AppendixE.Ref.comparison, ``WitsExt.benchmark_comparison)]
  let targets := #[
    ``AppendixA.price_concave_mark, ``AppendixA.price_concave_state,
    ``AppendixA.price_concave_site, ``AppendixA.clipped_concave_mark,
    ``AppendixA.clipped_concave_state, ``AppendixA.clipped_concave_site,
    ``AppendixABCDE.minimizer_lower,
    ``AppendixABCDE.all_policies, ``AppendixABCDE.stability]
  let mut names : NameSet := {}
  for i in [:e.header.moduleNames.size] do
    let mod := e.header.moduleNames[i]!.toString
    if mod.contains '.' then continue
    for c in e.header.moduleData[i]!.constants do
      names := names.insert c.name
  let mut todo := targets
  let mut deps : NameMap NameSet := {}
  let mut used : NameSet := {}
  while !todo.isEmpty do
    let k := todo.back!
    todo := todo.pop
    if used.contains k then continue
    used := used.insert k
    let c ← getConstInfo k
    let mut d : NameSet := {}
    for n in c.getUsedConstantsAsSet do
      if names.contains n then
        d := d.insert n
        todo := todo.push n
    deps := deps.insert k d
  let mut todoNames : NameSet := {}
  let mut replacements : NameMap Name := {}
  for (u,v) in pairs do
    unless used.contains u do throwError "unused replacement {u}"
    unless (←getConstInfo u).type == (←getConstInfo v).type do
      throwError "signatures differ {u} and {v}"
    logInfo m!"PASS identical types for {u} and {v}"
    todoNames := todoNames.insert u
    replacements := replacements.insert u v
  let mut pending := #[]
  repeat
    let prev := pending.size
    for (n,d) in deps do
      if todoNames.contains n then continue
      if d.toList.any todoNames.contains then
        todoNames := todoNames.insert n
        pending := pending.push n
    if prev == pending.size then break
  let total := pending.size
  logInfo m!"Found {total} downstream declarations"
  while !pending.isEmpty do
    let mut next := #[]
    for n in pending do
      let deps' := deps.find? n |>.getD {}
      if deps'.toList.any (fun k => todoNames.contains k && !replacements.contains k) then
        next := next.push n
        continue
      let .thmInfo c ← getConstInfo n | throwError "not a theorem {n}"
      let m := `WitsRechecked ++ n
      let body := c.value.replace fun ex => do
        let .const k lv := ex | none
        let k' ← replacements.find? k
        return .const k' lv
      liftCoreM <| addDecl (.thmDecl { c with name := m, value := body, all := [m] })
      replacements := replacements.insert n m
    unless next.size < pending.size do throwError "cycle {next}"
    pending := next
  logInfo m!"PASS {total} rederived theorems in WitsRechecked"
  for t in targets do
    let some t' := replacements.find? t | throwError "target missing {t}"
    unless (←getConstInfo t).type == (←getConstInfo t').type do
      throwError "different conclusion {t}"
    logInfo m!"PASS original statement of {t}"

#print axioms WitsRechecked.AppendixABCDE.minimizer_lower
#print axioms WitsRechecked.AppendixABCDE.all_policies
#print axioms WitsRechecked.AppendixABCDE.stability
