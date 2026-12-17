import MTestMain
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print AppendixA.Estimator
#print MainPaper.Gaussian.weighted
#print MainPaper.Gaussian.Test
#print MainPaper.Gaussian.Test.value
#print MainPaper.Gaussian.Test.a
#print MainPaper.Gaussian.Test.b
#print MainPaper.Gaussian.attainable
#print MainPaper.Gaussian.objective
#print MainPaper.Gaussian.base
#print MainPaper.Gaussian.A
#print MainPaper.Gaussian.B
#print MainPaper.Gaussian.C₁
#print MainPaper.Gaussian.C₂
#print MainPaper.Gaussian.quotient
#print MainPaper.Gaussian.prices
#print MainPaper.Gaussian.costIntegral
#print MainPaper.Gaussian.lower
#print MainPaper.Gaussian.Obstruction.tests
#print MainPaper.Gaussian.majorant
#check MainPaper.Gaussian.Test.derivatives
#print axioms MainPaper.Gaussian.Test.derivatives
#check MainPaper.Gaussian.expansion
#print axioms MainPaper.Gaussian.expansion
#check MainPaper.Gaussian.convex_moments
#print axioms MainPaper.Gaussian.convex_moments
#check MainPaper.Gaussian.convex_tests
#print axioms MainPaper.Gaussian.convex_tests
#check MainPaper.Gaussian.quotient_zero
#print axioms MainPaper.Gaussian.quotient_zero
#check MainPaper.Gaussian.quotient_singular
#print axioms MainPaper.Gaussian.quotient_singular
#check MainPaper.Gaussian.quotient_positive
#print axioms MainPaper.Gaussian.quotient_positive
#check MainPaper.Gaussian.infimum_nonnegative
#print axioms MainPaper.Gaussian.infimum_nonnegative
#check MainPaper.Gaussian.infimum_negative
#print axioms MainPaper.Gaussian.infimum_negative
#check MainPaper.Gaussian.mem_iff
#print axioms MainPaper.Gaussian.mem_iff
#check MainPaper.Gaussian.gaussian_tests
#print axioms MainPaper.Gaussian.gaussian_tests
#check MainPaper.Gaussian.closure_needed
#print axioms MainPaper.Gaussian.closure_needed
#check MainPaper.Gaussian.major
#print axioms MainPaper.Gaussian.major
#check MainPaper.Gaussian.majorant_bound
#print axioms MainPaper.Gaussian.majorant_bound
