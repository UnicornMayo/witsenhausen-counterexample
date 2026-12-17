import MBridgeSupport
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#check MainPaper.Gaussian.weighted_one
#print axioms MainPaper.Gaussian.weighted_one
#check MainPaper.Gaussian.local_bound
#print axioms MainPaper.Gaussian.local_bound
#print MainPaper.TwoActions.region
#check AppendixB.PairSupport.minimum
#print axioms AppendixB.PairSupport.minimum
#check AppendixB.PairSupport.formula
#print axioms AppendixB.PairSupport.formula
#check AppendixB.PairSupport.reduced_concave
#print axioms AppendixB.PairSupport.reduced_concave
#check AppendixB.PairSupport.concave
#print axioms AppendixB.PairSupport.concave
#check MainPaper.TwoActions.minimum
#print axioms MainPaper.TwoActions.minimum
#check MainPaper.TwoActions.minimum_extended
#print axioms MainPaper.TwoActions.minimum_extended
#check MainPaper.TwoActions.unmasked
#print axioms MainPaper.TwoActions.unmasked
#check MainPaper.TwoActions.binary_comparison
#print axioms MainPaper.TwoActions.binary_comparison
#check MainPaper.TwoActions.one_test
#print axioms MainPaper.TwoActions.one_test
#check MainPaper.TwoActions.one_test_equal
#print axioms MainPaper.TwoActions.one_test_equal
#check MainPaper.TwoActions.weight_change
#print axioms MainPaper.TwoActions.weight_change
#check MainPaper.TwoActions.convolution
#print axioms MainPaper.TwoActions.convolution
#check AppendixB.Weight.gaussian_eq
#print axioms AppendixB.Weight.gaussian_eq
#check MainPaper.Separation.second
#print axioms MainPaper.Separation.second
#check MainPaper.Separation.comparison
#print axioms MainPaper.Separation.comparison
#print MainPaper.Separation.Criteria
#check MainPaper.Separation.Criteria.separation_test
#print axioms MainPaper.Separation.Criteria.separation_test
#check MainPaper.Separation.Criteria.minima
#print axioms MainPaper.Separation.Criteria.minima
#check MainPaper.Separation.Criteria.components
#print axioms MainPaper.Separation.Criteria.components
#print MainPaper.Translation.ξ
#print MainPaper.Translation.remainder
#check MainPaper.Translation.pooled_band
#print axioms MainPaper.Translation.pooled_band
#check MainPaper.Translation.weighted_bound
#print axioms MainPaper.Translation.weighted_bound
#check MainPaper.Translation.translation
#print axioms MainPaper.Translation.translation
#check MainPaper.Translation.risk_translation
#print axioms MainPaper.Translation.risk_translation
#check MainPaper.Branches.single_switch
#print axioms MainPaper.Branches.single_switch
#print MainPaper.Branches.Piece
#print MainPaper.Branches.Switch
#print MainPaper.Branches.Chain
#print MainPaper.Branches.CentralProfile
#print MainPaper.Branches.HasVersion
#check MainPaper.Branches.Piece.smooth
#print axioms MainPaper.Branches.Piece.smooth
#check MainPaper.Branches.Piece.endpoints
#print axioms MainPaper.Branches.Piece.endpoints
#check MainPaper.Branches.Chain.centers
#print axioms MainPaper.Branches.Chain.centers
#check MainPaper.Branches.Chain.jumps
#print axioms MainPaper.Branches.Chain.jumps
#check MainPaper.Branches.central_branches
#print axioms MainPaper.Branches.central_branches
#check MainPaper.Branches.arbitrary_receiver
#print axioms MainPaper.Branches.arbitrary_receiver
#check MainPaper.Branches.graph_of_cost
#print axioms MainPaper.Branches.graph_of_cost
#check MainPaper.Branches.receiver_of_graph
#print axioms MainPaper.Branches.receiver_of_graph
#check MainPaper.Branches.joint_optimal_version
#print axioms MainPaper.Branches.joint_optimal_version
