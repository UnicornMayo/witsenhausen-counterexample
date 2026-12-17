import MBridgeAmendments
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#check WitsExt.Site.finite_weighted_bounded
#print axioms WitsExt.Site.finite_weighted_bounded
#check WitsExt.Predictor.minimizes
#print axioms WitsExt.Predictor.minimizes
#check WitsExt.Predictor.unique_ae
#print axioms WitsExt.Predictor.unique_ae
#check WitsExt.Motion.cut_motion_hessian_stopped
#print axioms WitsExt.Motion.cut_motion_hessian_stopped
#check WitsExt.Motion.cut_motion_hessian_max
#print axioms WitsExt.Motion.cut_motion_hessian_max
#check WitsExt.Hermite.posterior_tail_moments
#print axioms WitsExt.Hermite.posterior_tail_moments
#check WitsExt.Hermite.gain_moments
#print axioms WitsExt.Hermite.gain_moments
#check MainPaper.Rigid.entire_risk
#print axioms MainPaper.Rigid.entire_risk
