import LiveReview
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
#check WitsExt.Gap.Family.nested_supremum
#check WitsReview.first_variation
#check WitsReview.two_variations
#check WitsReview.saving_cross
#check WitsReview.retained_rate
run_cmd do
  let env ← getEnv
  let mut hit : Nat := 0
  for i in [:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! != `LiveReview then continue
    let cs := env.header.moduleData[i]!.constants
    let mut nt : Nat := 0
    for c in cs do
      if let .axiomInfo _ := c then throwError "unexpected project primitive {c.name}"
      if c.isTheorem then
        nt := nt+1
        let ax ← Lean.collectAxioms c.name
        for n in ax do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains n do
            throwError "unexpected dependency {n} for {c.name}"
        logInfo m!"{c.name} {ax}"
    hit := hit + 1
    logInfo m!"PASS {cs.size} additional declarations, {nt} theorem declarations, only standard axioms"
  unless hit == 1 do throwError "missing module"
