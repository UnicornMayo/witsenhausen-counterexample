import MainVerified
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#check AppendixABCDE.minimizer_lower
#print axioms AppendixABCDE.minimizer_lower
#check AppendixABCDE.all_policies
#print axioms AppendixABCDE.all_policies
#check AppendixABCDE.stability
#print axioms AppendixABCDE.stability
#check MainPaper.Benchmark.joint_lower
#print axioms MainPaper.Benchmark.joint_lower
#check MainPaper.Benchmark.relative_cost
#print axioms MainPaper.Benchmark.relative_cost
#check MainPaper.Response.switch_response
#print axioms MainPaper.Response.switch_response
#check MainPaper.Cross.mistakes
#print axioms MainPaper.Cross.mistakes
#check MainPaper.Branches.joint_optimal_version
#print axioms MainPaper.Branches.joint_optimal_version
#check MainPaper.Gaussian.gaussian_tests
#print axioms MainPaper.Gaussian.gaussian_tests
#check Bellman.theorem_4_8
#print axioms Bellman.theorem_4_8
#check GridTransfer.BellmanLink.spacing_from_sweeps
#print axioms GridTransfer.BellmanLink.spacing_from_sweeps
