import MScalarResult
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print MainPaper.Scalar.Params
#print MainPaper.Scalar.Params.Valid
#print MainPaper.Scalar.Params.bound
#print MainPaper.Scalar.lower
#print MainPaper.Scalar.ranks
#print MainPaper.Scalar.Layout
#print MainPaper.Scalar.Shape
#print MainPaper.Scalar.action
#print MainPaper.Scalar.ctrl
#print MainPaper.Scalar.groups
#print MainPaper.Scalar.proxy
#print MainPaper.Scalar.fitted
#print MainPaper.Scalar.change
#print MainPaper.Scalar.Estimates
#check MainPaper.Scalar.rank_uniform
#print axioms MainPaper.Scalar.rank_uniform
#check MainPaper.Scalar.rank_representation
#print axioms MainPaper.Scalar.rank_representation
#check MainPaper.Scalar.partition_policy
#print axioms MainPaper.Scalar.partition_policy
#check MainPaper.Scalar.embed_inner
#print axioms MainPaper.Scalar.embed_inner
#check MainPaper.Scalar.embed_norm_sq
#print axioms MainPaper.Scalar.embed_norm_sq
#check MainPaper.Scalar.embed_inner_center
#print axioms MainPaper.Scalar.embed_inner_center
#check MainPaper.Scalar.change_centered
#print axioms MainPaper.Scalar.change_centered
#check MainPaper.Scalar.group_first
#print axioms MainPaper.Scalar.group_first
#check MainPaper.Scalar.proxy_le
#print axioms MainPaper.Scalar.proxy_le
#check MainPaper.Scalar.compare
#print axioms MainPaper.Scalar.compare
#check MainPaper.Scalar.zero_allowance
#print axioms MainPaper.Scalar.zero_allowance
#check MainPaper.Scalar.scalar
#print axioms MainPaper.Scalar.scalar
#check MainPaper.Scalar.scalar_witness
#print axioms MainPaper.Scalar.scalar_witness
