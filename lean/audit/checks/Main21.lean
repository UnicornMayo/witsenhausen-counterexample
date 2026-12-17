import MOrderedGroups
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print MainPaper.Ordered.R
#print MainPaper.Ordered.Γ
#print MainPaper.Ordered.Asc
#print MainPaper.Ordered.Attained
#print MainPaper.Ordered.ceiling
#print MainPaper.Ordered.cap
#print MainPaper.Ordered.penalty
#check MainPaper.Ordered.neighbors
#print axioms MainPaper.Ordered.neighbors
#check MainPaper.Ordered.minimum
#print axioms MainPaper.Ordered.minimum
#check MainPaper.Ordered.form_deficit
#print axioms MainPaper.Ordered.form_deficit
#check MainPaper.Ordered.adjacent
#print axioms MainPaper.Ordered.adjacent
#check MainPaper.Ordered.ordered_supports_iff
#print axioms MainPaper.Ordered.ordered_supports_iff
#check MainPaper.Ordered.integrated
#print axioms MainPaper.Ordered.integrated
#check MainPaper.Ordered.increment_nonneg
#print axioms MainPaper.Ordered.increment_nonneg
#check MainPaper.Ordered.adjacent_lower
#print axioms MainPaper.Ordered.adjacent_lower
