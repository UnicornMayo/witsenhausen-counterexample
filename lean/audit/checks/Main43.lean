import MProjectionMain
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print MainPaper.Budget.clip
#print MainPaper.Budget.proj
#print MainPaper.Budget.duo
#print MainPaper.Budget.Binary.harmonic
#check MainPaper.Budget.clip_bounds
#print axioms MainPaper.Budget.clip_bounds
#check MainPaper.Budget.Data.proj_mem
#print axioms MainPaper.Budget.Data.proj_mem
#check MainPaper.Budget.Data.interior
#print axioms MainPaper.Budget.Data.interior
#check MainPaper.Budget.Data.endpoints
#print axioms MainPaper.Budget.Data.endpoints
#check MainPaper.Budget.Data.pair_le
#print axioms MainPaper.Budget.Data.pair_le
#check MainPaper.Budget.count_pairs
#print axioms MainPaper.Budget.count_pairs
#check MainPaper.Budget.adjacent_projections
#print axioms MainPaper.Budget.adjacent_projections
