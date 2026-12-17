import MResponseResult
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print MainPaper.Carry.Policy
#print MainPaper.Strict.Optimal
#print MainPaper.Response.Minimum
#print MainPaper.Response.fitted
#print MainPaper.Response.window
#print MainPaper.Response.side
#print MainPaper.Response.moved
#print MainPaper.Response.law
#print MainPaper.Response.assignment
#print MainPaper.Response.d
#print MainPaper.Response.W
#print MainPaper.Response.Γ
#print MainPaper.Response.Λ
#print MainPaper.Response.response
#print MainPaper.Response.weightedNorm
#print MainPaper.Response.Contraction
#print MainPaper.Response.Crossings
#check MainPaper.Response.assignment_exact
#print axioms MainPaper.Response.assignment_exact
#check MainPaper.Response.assignment_law
#print axioms MainPaper.Response.assignment_law
#check MainPaper.Response.velocity
#print axioms MainPaper.Response.velocity
#check MainPaper.Response.derivative_law
#print axioms MainPaper.Response.derivative_law
#check MainPaper.Response.residual_limit
#print axioms MainPaper.Response.residual_limit
#check MainPaper.Response.variation
#print axioms MainPaper.Response.variation
#check MainPaper.Response.switch
#print axioms MainPaper.Response.switch
#check MainPaper.Response.switch_vector
#print axioms MainPaper.Response.switch_vector
#check MainPaper.Response.lambda_quad
#print axioms MainPaper.Response.lambda_quad
#check MainPaper.Response.transform_spikes
#print axioms MainPaper.Response.transform_spikes
#check MainPaper.Response.gamma_quad
#print axioms MainPaper.Response.gamma_quad
#check MainPaper.Response.kernel_combo_ne
#print axioms MainPaper.Response.kernel_combo_ne
#check MainPaper.Response.matrix_result
#print axioms MainPaper.Response.matrix_result
#check MainPaper.Response.switch_response
#print axioms MainPaper.Response.switch_response
