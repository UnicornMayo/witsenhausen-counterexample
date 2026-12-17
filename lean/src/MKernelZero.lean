import MKernelGrowth
noncomputable section
namespace MainPaper.Kernel
open MeasureTheory AppendixA AppendixD.Bayes AppendixF Set AppendixE.Series
set_option maxHeartbeats 1800000

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- Integration by parts removes g'−z(g−s) and leaves the squared error. -/
theorem risk_zero (hp : μ ≠ 0) (s : ℝ) :
    risk (Mix.g μ) s = ∫ y, (A μ y - s * B μ y) * ψ 0 (y-s) := by
  have : NeZero μ := ⟨hp⟩
  let ν := (μ univ)⁻¹ • μ
  have : IsProbabilityMeasure ν := isProbabilityMeasureSMul
  obtain ⟨hi,hv⟩ := fit_integration (ν:=ν) measurable_id s
    (show (1:ℝ) ∈ Icc 0 1 by simp) (show (0:ℝ) ∈ Icc 0 1 by simp)
  have hi' := (Mix.estimator hp).int_risk s
  rw [risk,←integral_add_left_eq_self (fun y => (A μ y - s * B μ y) * ψ 0 (y-s)) s,
    ← add_zero (∫ z, riskAt (Mix.g μ) s z), ←hv,←integral_add hi' hi]
  apply integral_congr_ae
  filter_upwards with z
  unfold A B
  rw [norm_fit hp,(fit_score (ν:=ν) measurable_id (s+z)).deriv]
  simp only [ψ,H,riskAt,err,drift,add_sub_cancel_left,ν]
  ring
#print axioms risk_zero
end MainPaper.Kernel
