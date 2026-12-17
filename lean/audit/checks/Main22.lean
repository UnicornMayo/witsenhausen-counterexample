import MKernelMain
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print MainPaper.Kernel.L
#print MainPaper.Kernel.A
#print MainPaper.Kernel.B
#print MainPaper.Kernel.post
#check MainPaper.Kernel.hermite_formula
#print axioms MainPaper.Kernel.hermite_formula
#check MainPaper.Kernel.correction
#print axioms MainPaper.Kernel.correction
#check MainPaper.Kernel.derivative_growth
#print axioms MainPaper.Kernel.derivative_growth
#check MainPaper.Kernel.conv_deriv
#print axioms MainPaper.Kernel.conv_deriv
#check MainPaper.Kernel.risk_zero
#print axioms MainPaper.Kernel.risk_zero
#check MainPaper.Kernel.all_derivatives
#print axioms MainPaper.Kernel.all_derivatives
#check MainPaper.Kernel.post_integrand_int
#print axioms MainPaper.Kernel.post_integrand_int
#check MainPaper.Kernel.post_integral
#print axioms MainPaper.Kernel.post_integral
#check MainPaper.Kernel.post_int
#print axioms MainPaper.Kernel.post_int
#check MainPaper.Kernel.signed_kernel
#print axioms MainPaper.Kernel.signed_kernel
#check MainPaper.Kernel.posterior_derivatives
#print axioms MainPaper.Kernel.posterior_derivatives
#check MainPaper.Kernel.post_add
#print axioms MainPaper.Kernel.post_add
