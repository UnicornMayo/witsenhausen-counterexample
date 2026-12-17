import XBinarySpecialize
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
open Lean Elab Command
set_option maxHeartbeats 40000000
set_option maxRecDepth 10000

run_cmd do
  let e ← getEnv
  let mut roots := #[``WitsExt.Binary.binary_end, ``WitsExt.Binary.binary_end380,
    ``WitsExt.Binary.centered380]
  let mut seen : NameSet := {}
  let deny := #[``AppendixE.End.binary_end, ``AppendixE.End.Centered.binary_end,
       ``AppendixE.End.Centered.estimate, ``AppendixE.End.Wtail]
  for n in roots do
    let ax ← collectAxioms n
    for a in ax do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "unexpected dependency {a} for {n}"
  while !roots.isEmpty do
    let n := roots.back!
    roots := roots.pop
    if seen.contains n then continue
    if deny.contains n then throwError "used old proof {n}"
    seen := seen.insert n
    let some ci := e.find? n | throwError "missing {n}"
    for k in ci.getUsedConstantsAsSet do
      if !seen.contains k then roots := roots.push k
  unless seen.contains ``WitsExt.Binary.W_negative do throwError "missing new comparison"
  unless seen.contains ``AppendixE.End.Wmgf do throwError "missing MGF"
  logInfo m!"PASS {seen.toList.length} transitive constants, with no dependency on the old terminal or translated-tail bounds"
  for (u,v) in [(``WitsExt.Binary.binary_end380, ``AppendixE.End.binary_end),
                (``WitsExt.Binary.centered380, ``AppendixE.End.Centered.binary_end)] do
    let newType := (←getConstInfo u).type
    let oldType := (←getConstInfo v).type
    unless newType == oldType do throwError "type mismatch {u} vs {v}"
    logInfo m!"PASS identical theorem types for {u} and {v}"
