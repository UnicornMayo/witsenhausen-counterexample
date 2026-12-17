import Witsenhausen.Bellman
import Witsenhausen.Bellman.Nonattainment
import Lean.Util.CollectAxioms

open Lean Bellman

-- Fail if any local declaration introduces an axiom, or uses a proof
-- depending on an axiom other than the three standard Lean ones.
run_cmd do
  let env ← getEnv
  let ok := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut nModules : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if ("Witsenhausen.Bellman".toName).isPrefixOf m then
      nModules := nModules + 1
      for n in d.constNames do
        if let some ci := env.find? n then
          if let .axiomInfo _ := ci then
            throwError "Unexpected axiom {n}"
          if ci.isTheorem then thms := thms + 1
          let deps ← collectAxioms n
          for ax in deps do
            unless ok.contains ax do
              throwError "Unexpected dependency {ax} in {n}"
          count := count + 1
        else
          throwError "Missing imported declaration {n}"
  unless nModules == 20 do throwError "Expected 20 project modules, saw {nModules}"
  unless count > 0 do throwError "No declarations inspected"
  logInfo m!"Checked the axiom dependencies of {count} declarations, including {thms} theorem declarations, in {nModules} project modules."

#check gaussian_continuous_comparison
#check continuous_comparison
#check Sites.bridge
#check Sites.Selected.tests
#check Graph.edge_lower_iff
#check Graph.all_paths_iff
#print axioms gaussian_continuous_comparison
#print axioms continuous_comparison
#print axioms Sites.bridge
#print axioms Sites.certified_lower
#print axioms Sites.Selected.exclude_edge
#print axioms Graph.edge_lower_iff
#print axioms Graph.all_paths_iff
#print axioms binaryPrice_isLeast
#print axioms error_budget
#print axioms Sites.gaussian_pair_minimum
#print axioms Sites.gaussian_budget
#print axioms Sites.PairMinimum.at_site
#print axioms Sites.Admitted.rounded_excess
#print axioms excess_cost
#print axioms passing_probability_pos
#print axioms nonattainment
#check Graph.fwd_recursion
#print axioms Graph.fwd_recursion
#check Graph.back_recursion
#print axioms Graph.back_recursion
#check Graph.fwd_unique
#print axioms Graph.fwd_unique
#check Graph.back_unique
#print axioms Graph.back_unique
#check Graph.consecutive
#print axioms Graph.consecutive
#check Sites.Selected.exclude_policy_edge
#print axioms Sites.Selected.exclude_policy_edge
#check theorem_4_8
#print axioms theorem_4_8
#check Sweep.correct
#print axioms Sweep.correct
#check Graph.Plan.exists_of_bounds
#print axioms Graph.Plan.exists_of_bounds
#check Graph.Plan.visits
#print axioms Graph.Plan.visits
#check Graph.algorithm_one
#print axioms Graph.algorithm_one
#check Graph.Plan.witness
#print axioms Graph.Plan.witness
#check Graph.finite_test
#print axioms Graph.finite_test
#check selected_survives
#print axioms selected_survives
