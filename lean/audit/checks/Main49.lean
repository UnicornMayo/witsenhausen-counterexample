import MRegretResult
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print MainPaper.Cross.Jump.frac
#print MainPaper.Cross.Jump.Valid
#print MainPaper.Cross.Density
#print MainPaper.Cross.Bounds
#print MainPaper.Cross.Conclusion
#print MainPaper.Cross.CentralJumps
#check MainPaper.Cross.fraction_length
#print axioms MainPaper.Cross.fraction_length
#check MainPaper.Cross.mistakes
#print axioms MainPaper.Cross.mistakes
#check MainPaper.Cross.Bounds.min_jump
#print axioms MainPaper.Cross.Bounds.min_jump
#check MainPaper.Cross.joint_refit
#print axioms MainPaper.Cross.joint_refit
#check MainPaper.Cross.response_cost
#print axioms MainPaper.Cross.response_cost
#check MainPaper.Cross.central_jumps_left
#print axioms MainPaper.Cross.central_jumps_left
#check MainPaper.Cross.benchmark_budget
#print axioms MainPaper.Cross.benchmark_budget
#check MainPaper.Cross.near_optimal
#print axioms MainPaper.Cross.near_optimal
#check MainPaper.Cross.any_best_response
#print axioms MainPaper.Cross.any_best_response
