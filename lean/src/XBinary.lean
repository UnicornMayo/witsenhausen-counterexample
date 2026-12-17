import EEndBinary

/-! Appendix E.4. Terminal comparison for arbitrary positive spacing. -/
noncomputable section
namespace WitsExt.Binary
open MeasureTheory Real Set AppendixA AppendixE.End AppendixD.Bayes AppendixD.Overlap
set_option maxHeartbeats 1600000

variable {t L R ν a : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- Lemma E.4, with t unrestricted except for positivity and the stated odds bounds. -/
theorem binary_end (hμ : μ ≠ 0) (hr : 0 < R) (hs : μ.support ⊆ Icc (-R) R)
    (hm : ∫ x, x ∂μ = 0) (hv : ∫ x, x^2 ∂μ = μ.real univ * ν)
    (ha : 0 < a) (ht : 0 < t) (hl : R*t/2 ≤ L) (hL : L ≤ log (μ.real univ / a) - ν/2) :
    binary t L * (max (1-ν*exp (ν/2)/t*(R/2+(exp (R*(t/2+L/t))-Φ (t/2))/R)) 0)^2 ≤
      penalty μ (atom a t) id id / a :=
  binary_end_of_cdf hμ hr hs hm hv ha ht hl hL le_rfl

#print axioms centered_binary
#print axioms binary_end
end WitsExt.Binary
