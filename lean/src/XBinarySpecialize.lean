import XBinary
import DShortDerivative

/-! Recover the original two-point bound as a consequence of the general one. -/
noncomputable section
namespace WitsExt.Binary
open MeasureTheory Real Set AppendixA AppendixE.End AppendixD.Bayes AppendixD.Overlap
set_option maxHeartbeats 1600000

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ → ℝ} {R ν t L a : ℝ}

/-- The original bound on a general controlled state. -/
theorem centered380 (h : Centered μ S R ν) (ha : 0 < a)
    (ht : 3.80 ≤ t) (hl : R*t/2 ≤ L) (hL : L ≤ log (μ.real univ / a) - ν/2) :
    binary t L * (max (1-ν*exp (ν/2)/t*(R/2+(exp (R*(t/2+L/t))-0.96)/R)) 0)^2 ≤
      penalty μ (atom a t) S id / a :=
  centered_binary h ha (by linarith) hl hL (cdf96 (by linarith))

/-- The same statement as the earlier AppendixE.End.binary_end. -/
theorem binary_end380 (hμ : μ ≠ 0) (hr : 0 < R) (hs : μ.support ⊆ Icc (-R) R)
    (hm : ∫ x, x ∂μ = 0) (hv : ∫ x, x^2 ∂μ = μ.real univ * ν)
    (ha : 0 < a) (ht : 3.80 ≤ t) (hl : R*t/2 ≤ L) (hL : L ≤ log (μ.real univ / a) - ν/2) :
    binary t L * (max (1-ν*exp (ν/2)/t*(R/2+(exp (R*(t/2+L/t))-0.96)/R)) 0)^2 ≤
      penalty μ (atom a t) id id / a :=
  binary_end_of_cdf hμ hr hs hm hv ha (by linarith) hl hL (cdf96 (by linarith))

#print axioms cdf96
#print axioms centered380
#print axioms binary_end380
end WitsExt.Binary
