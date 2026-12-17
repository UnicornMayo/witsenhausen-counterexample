import MStrictResult
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print MainPaper.Carry.Policy
#print MainPaper.Strict.Optimal
#print MainPaper.Strict.Test
#print MainPaper.Strict.rankMeasure
#print MainPaper.Strict.obs
#print MainPaper.Strict.K
#print MainPaper.Strict.K'
#print MainPaper.Strict.energy
#print MainPaper.Strict.gain
#print MainPaper.Strict.Realizes
#check MainPaper.Strict.quantile_regular
#print axioms MainPaper.Strict.quantile_regular
#check MainPaper.Strict.area_uniform
#print axioms MainPaper.Strict.area_uniform
#check MainPaper.Strict.Regular.quadratic
#print axioms MainPaper.Strict.Regular.quadratic
#check MainPaper.Strict.Regular.contract
#print axioms MainPaper.Strict.Regular.contract
#check MainPaper.Strict.Regular.extension
#print axioms MainPaper.Strict.Regular.extension
#check MainPaper.Strict.inner_kernel_analytic
#print axioms MainPaper.Strict.inner_kernel_analytic
#check MainPaper.Strict.analytic_unique
#print axioms MainPaper.Strict.analytic_unique
#check MainPaper.Strict.parts
#print axioms MainPaper.Strict.parts
#check MainPaper.Strict.Regular.extended_parts
#print axioms MainPaper.Strict.Regular.extended_parts
#check MainPaper.Strict.Regular.atom
#print axioms MainPaper.Strict.Regular.atom
#check MainPaper.Strict.Regular.on_spike
#print axioms MainPaper.Strict.Regular.on_spike
#check MainPaper.Strict.gap
#print axioms MainPaper.Strict.gap
#check MainPaper.Strict.Regular.local_bound
#print axioms MainPaper.Strict.Regular.local_bound
#check MainPaper.Strict.Regular.finite_change
#print axioms MainPaper.Strict.Regular.finite_change
#check MainPaper.Strict.regular
#print axioms MainPaper.Strict.regular
#check MainPaper.Strict.strict
#print axioms MainPaper.Strict.strict
