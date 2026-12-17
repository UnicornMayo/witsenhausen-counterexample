import KernelSound
import Input
import HatData
import SampleCheck
import SourceBox
import SourceCheck
import CubicCheck
import TiltTable

/-! All concrete computations consumed by the kernel proof of Appendix C.
The verifier and data occur explicitly here. No correctness claim about
the software that supplied the tables or the hints is required. -/
namespace Grid
class Receipts : Prop where
  accepted : check inputs candidates = true
  sample_check : BinaryBox.audit inputs = true
  cubic_check : CubicBox.audit inputs = true
  source_check : SourceKernel.Accurate inputs
  shape_check : sourceOK (make inputs) = true
  source_total : massRight inputs 0 + mu inputs (-1920) = total
  source_length : (inputs[0]?.getD #[]).size ≤ 1601
end Grid
