import MBudgetResult
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print MainPaper.Budget.Data
#print MainPaper.Budget.ν
#print MainPaper.Budget.total
#print MainPaper.Budget.risk
#print MainPaper.Budget.err
#print MainPaper.Budget.mean
#print MainPaper.Budget.price
#print MainPaper.Budget.charge
#print MainPaper.Budget.Feasible
#check MainPaper.Budget.Data.minimum
#print axioms MainPaper.Budget.Data.minimum
#check MainPaper.Budget.Data.charge_int
#print axioms MainPaper.Budget.Data.charge_int
#check MainPaper.Budget.Data.price_min
#print axioms MainPaper.Budget.Data.price_min
#check MainPaper.Budget.Data.feasible_iff
#print axioms MainPaper.Budget.Data.feasible_iff
#check MainPaper.Budget.Data.budgets
#print axioms MainPaper.Budget.Data.budgets
#check MainPaper.Budget.project_binary
#print axioms MainPaper.Budget.project_binary
#print MainPaper.Budget.Binary.harmonic
#print MainPaper.Budget.Binary.attainable
#print MainPaper.Budget.Binary.dual
#check MainPaper.Budget.Binary.harmonic_min
#print axioms MainPaper.Budget.Binary.harmonic_min
#check MainPaper.Budget.Binary.error_budget
#print axioms MainPaper.Budget.Binary.error_budget
