import MBridgeApplication
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print AppendixA.Estimator
#print AppendixB.component
#print AppendixB.Center
#print Grid.CompleteAt
#print Grid.Fail
#print Grid.scaled
#print MainPaper.Benchmark.adjusted
#print AppendixB.Family.Realizes
#print AppendixC.Source.Book.average
#print AppendixB.restrictedValue
#print AppendixD.Location
#print AppendixD.Row
#print AppendixD.ExteriorLow
#print AppendixD.NearestZero
#print MainPaper.Benchmark.Neighbors
#print AppendixABCD.jointJ
#print AppendixABCD.jointReceiver
#check MainPaper.Benchmark.separation
#print axioms MainPaper.Benchmark.separation
#check MainPaper.Benchmark.exact_minima
#print axioms MainPaper.Benchmark.exact_minima
#check MainPaper.Benchmark.rounded
#print axioms MainPaper.Benchmark.rounded
#check MainPaper.Benchmark.two_minima
#print axioms MainPaper.Benchmark.two_minima
#check MainPaper.Benchmark.path_localization
#print axioms MainPaper.Benchmark.path_localization
#check MainPaper.Benchmark.middle_centers
#print axioms MainPaper.Benchmark.middle_centers
#check AppendixABCDE.minimizer_lower
#print axioms AppendixABCDE.minimizer_lower
#check AppendixABCDE.all_policies
#print axioms AppendixABCDE.all_policies
#check MainPaper.Benchmark.joint_lower
#print axioms MainPaper.Benchmark.joint_lower
#check MainPaper.Benchmark.relative_cost
#print axioms MainPaper.Benchmark.relative_cost
