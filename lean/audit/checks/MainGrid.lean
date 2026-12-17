import VerifiedGridBellman
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
#check GridTransfer.Exterior.zero_prefix_forward
#print axioms GridTransfer.Exterior.zero_prefix_forward
#check GridTransfer.BellmanLink.spacing_from_sweeps
#print axioms GridTransfer.BellmanLink.spacing_from_sweeps
#check GridTransfer.rounding_margin_exact
#print axioms GridTransfer.rounding_margin_exact
