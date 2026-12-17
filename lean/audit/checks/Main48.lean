import MBridgeBellman
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#check Bellman.nonattainment
#print axioms Bellman.nonattainment
#print Bellman.Graph
#print Bellman.Graph.Consecutive
#check Bellman.theorem_4_8
#print axioms Bellman.theorem_4_8
#check Bellman.Graph.algorithm_one
#print axioms Bellman.Graph.algorithm_one
#check Bellman.Graph.finite_test
#print axioms Bellman.Graph.finite_test
#check Bellman.selected_survives
#print axioms Bellman.selected_survives
