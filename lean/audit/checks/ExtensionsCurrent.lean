import A1Bounded
import XHermiteTail
import XMotionInitial
import XPredictor
import Lean.Util.CollectAxioms

/-! Inspection only. No proof in the package imports this file.
Check dependencies of all theorem declarations in each project module. -/
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
def auditedModules : Array String := #[
  "A1Bounded",
  "XHermiteTail",
  "XMotionInitial",
  "XPredictor"
]

run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut hit : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]!
    if !auditedModules.contains name.toString then continue
    hit := hit+1
    let symbols := env.header.moduleData[i]!.constants
    let mut nt : Nat := 0
    for c in symbols do
      if let .axiomInfo _ := c then
        throwError "unexpected primitive {c.name} in {name}"
      if c.isTheorem then
        nt := nt+1
        for ax in ← Lean.collectAxioms c.name do
          unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
            throwError "unexpected dependency {ax} for {c.name} in {name}"
    logInfo m!"{name}   {nt} theorem declarations"
    total := total+symbols.size
    thms := thms+nt
  unless hit == auditedModules.size do
    throwError "incomplete module list, loaded {hit} of {auditedModules.size}"
  logInfo m!"PASS {hit} project modules, {total} declarations, {thms} theorem declarations"
  logInfo "PASS no declared project axioms, all theorem dependencies within propext, Classical.choice, Quot.sound"

open WitsExt
#check Site.finite_weighted_bounded
#print axioms Site.finite_weighted_bounded
#check Predictor.excess
#print axioms Predictor.excess
#check Predictor.minimizes
#print axioms Predictor.minimizes
#check Predictor.unique_ae
#print axioms Predictor.unique_ae
#check Predictor.unbounded_below
#print axioms Predictor.unbounded_below
#check Motion.negative_initial_counterexample
#print axioms Motion.negative_initial_counterexample
#check Motion.cut_motion_hessian_stopped
#print axioms Motion.cut_motion_hessian_stopped
#check Hermite.posterior_tail_moments
#print axioms Hermite.posterior_tail_moments
#check Hermite.gain_moments
#print axioms Hermite.gain_moments
#check Overlap.normalized_moments
#print axioms Overlap.normalized_moments
