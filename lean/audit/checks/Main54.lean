import MStopMain
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print MainPaper.Stop.Setup
#print MainPaper.Stop.stage
#print MainPaper.Stop.second
#print MainPaper.Stop.affine
#print MainPaper.Stop.signed
#check MainPaper.Stop.signed_eq
#print axioms MainPaper.Stop.signed_eq
#check MainPaper.Stop.signed_le
#print axioms MainPaper.Stop.signed_le
#check MainPaper.Stop.on_tail
#print axioms MainPaper.Stop.on_tail
#check MainPaper.Stop.Setup.tail_price
#print axioms MainPaper.Stop.Setup.tail_price
#check MainPaper.Stop.charge
#print axioms MainPaper.Stop.charge
#check MainPaper.Stop.affine_point
#print axioms MainPaper.Stop.affine_point
#check MainPaper.Stop.stop
#print axioms MainPaper.Stop.stop
#check MainPaper.Stop.stop_only
#print axioms MainPaper.Stop.stop_only
#check MainPaper.Stop.stop_real
#print axioms MainPaper.Stop.stop_real
#check MainPaper.Stop.stop_only_real
#print axioms MainPaper.Stop.stop_only_real
#check MainPaper.Stop.quadratic_case
#print axioms MainPaper.Stop.quadratic_case
