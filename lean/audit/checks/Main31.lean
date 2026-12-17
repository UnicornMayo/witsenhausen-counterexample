import MRigidResult
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#print MainPaper.Rigid.inverse
#print MainPaper.Rigid.Stationary
#print MainPaper.Rigid.Sender
#print MainPaper.Rigid.law
#check MainPaper.Rigid.entire_derivative
#print axioms MainPaper.Rigid.entire_derivative
#check MainPaper.Rigid.entire_inverse
#print axioms MainPaper.Rigid.entire_inverse
#check MainPaper.Rigid.Stationary.action_diffuse
#print axioms MainPaper.Rigid.Stationary.action_diffuse
#check MainPaper.Rigid.translation_zero
#print axioms MainPaper.Rigid.translation_zero
#check MainPaper.Rigid.Stationary.means
#print axioms MainPaper.Rigid.Stationary.means
#check MainPaper.Rigid.Sender.threshold
#print axioms MainPaper.Rigid.Sender.threshold
#check MainPaper.Rigid.sender_of_best
#print axioms MainPaper.Rigid.sender_of_best
#check MainPaper.Rigid.sender_of_policy
#print axioms MainPaper.Rigid.sender_of_policy
#check MainPaper.Rigid.same_inverse
#print axioms MainPaper.Rigid.same_inverse
#check MainPaper.Rigid.joint_identification
#print axioms MainPaper.Rigid.joint_identification
#check MainPaper.Rigid.policy_identification
#print axioms MainPaper.Rigid.policy_identification
#check MainPaper.Rigid.polynomial_identification
#print axioms MainPaper.Rigid.polynomial_identification
#check MainPaper.Rigid.affine_identification
#print axioms MainPaper.Rigid.affine_identification
#check MainPaper.Rigid.rigidity
#print axioms MainPaper.Rigid.rigidity
