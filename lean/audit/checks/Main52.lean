import MLocalResult
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print MainPaper.Local.Scheme
#print MainPaper.Local.Scheme.Valid
#print MainPaper.Local.Group
#print MainPaper.Local.FiniteTerms
#print MainPaper.Local.T
#print MainPaper.Local.localCost
#print MainPaper.Local.Partition.ofCorrections
#print MainPaper.Local.Partition.Bounds
#print MainPaper.Local.Partition.total
#check MainPaper.Local.reflect
#print axioms MainPaper.Local.reflect
#check MainPaper.Local.local_identity
#print axioms MainPaper.Local.local_identity
#check MainPaper.Local.interval_mass
#print axioms MainPaper.Local.interval_mass
#check MainPaper.Local.endpoint_sum
#print axioms MainPaper.Local.endpoint_sum
#check MainPaper.Local.local_total
#print axioms MainPaper.Local.local_total
#check MainPaper.Local.fitted_local
#print axioms MainPaper.Local.fitted_local
#check MainPaper.Local.joint_iff_finite_error
#print axioms MainPaper.Local.joint_iff_finite_error
#check MainPaper.Local.receiver_split
#print axioms MainPaper.Local.receiver_split
#check MainPaper.Local.local_comparison
#print axioms MainPaper.Local.local_comparison
