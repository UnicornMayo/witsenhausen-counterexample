import MCarryResult
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print MainPaper.Carry.Policy
#print MainPaper.Carry.Quantile
#print MainPaper.Carry.Shift
#print MainPaper.Carry.Quantile.move
#print MainPaper.Carry.dT
#print MainPaper.Carry.area
#print MainPaper.Carry.change
#print MainPaper.Carry.J
#print MainPaper.Scalar.fittedCost
#check MainPaper.Carry.mass
#print axioms MainPaper.Carry.mass
#check MainPaper.Carry.atom
#print axioms MainPaper.Carry.atom
#check MainPaper.Carry.chain
#print axioms MainPaper.Carry.chain
#check MainPaper.Carry.Shift.bounded_test
#print axioms MainPaper.Carry.Shift.bounded_test
#check MainPaper.Carry.Shift.ofPieces
#print axioms MainPaper.Carry.Shift.ofPieces
#check MainPaper.Carry.linear_piece
#print axioms MainPaper.Carry.linear_piece
#check MainPaper.Carry.Quantile.switch_motion
#print axioms MainPaper.Carry.Quantile.switch_motion
#check MainPaper.Carry.RankPolicy.transport
#print axioms MainPaper.Carry.RankPolicy.transport
#check MainPaper.Carry.Uchange_signed
#print axioms MainPaper.Carry.Uchange_signed
#check MainPaper.Carry.refitting
#print axioms MainPaper.Carry.refitting
#check MainPaper.Carry.covariance_saving
#print axioms MainPaper.Carry.covariance_saving
#check MainPaper.Carry.carry
#print axioms MainPaper.Carry.carry
#check MainPaper.Carry.smooth_carry
#print axioms MainPaper.Carry.smooth_carry
#check MainPaper.Carry.jump_contribution
#print axioms MainPaper.Carry.jump_contribution
#check MainPaper.Carry.density_carry
#print axioms MainPaper.Carry.density_carry
