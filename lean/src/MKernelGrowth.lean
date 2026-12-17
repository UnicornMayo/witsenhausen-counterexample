import MKernelBase
noncomputable section
namespace MainPaper.Kernel
open MeasureTheory AppendixA AppendixD.Bayes AppendixF Set MainPaper.Ordered
set_option maxHeartbeats 1400000
variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hp : μ ≠ 0)
include hp

theorem norm_fit : Mix.g μ = fit ((μ univ)⁻¹ • μ) id := by
  have : NeZero μ := ⟨hp⟩
  have : IsProbabilityMeasure ((μ univ)⁻¹ • μ) := isProbabilityMeasureSMul
  funext y
  have hc := inv_ne_zero (ENNReal.toReal_pos (Mix.mass hp).ne' (measure_lt_top μ univ).ne).ne'
  rw [fit,posterior_integral measurable_id]
  simp only [Mix.g,Mix.q,Mix.p,den,lk,id_eq,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_inv,mul_div_mul_left _ _ hc]

theorem derivative_growth :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |deriv (Mix.g μ) y| ≤ K*(1+y^2) := by
  have : NeZero μ := ⟨hp⟩
  let ν := (μ univ)⁻¹ • μ
  have : IsProbabilityMeasure ν := isProbabilityMeasureSMul
  obtain ⟨K,hK,h⟩ := variance_growth (ν:=ν) measurable_id
  refine ⟨K,hK,fun y => ?_⟩
  rw [norm_fit hp,(fit_score (ν:=ν) measurable_id y).deriv]
  have hn : 0 ≤ variance ν id (fit ν id) y := integral_nonneg fun _ => sq_nonneg _
  rw [abs_of_nonneg hn]
  exact h y

theorem A_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |A μ y| ≤ C*(1+y^2) := by
  obtain ⟨K,hK,h⟩ := derivative_growth hp
  obtain ⟨k,hk,hg⟩ := (Mix.estimator hp).err_sq 0
  simp only [err,zero_add,sub_zero] at hg
  refine ⟨K+2*k+1,by positivity,fun y => ?_⟩
  unfold A
  rw [abs_le]
  have hd := abs_le.mp (h y)
  constructor <;> linarith only [hd.1,hd.2,hg y,sq_nonneg (Mix.g μ y),
    sq_nonneg (Mix.g μ y - y),sq_nonneg (Mix.g μ y + y),sq_nonneg y]

theorem B_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |B μ y| ≤ C*(1+y^2) := by
  obtain ⟨k,hk,hg⟩ := (Mix.estimator hp).err_sq 0
  simp only [err,zero_add,sub_zero] at hg
  refine ⟨k+2,by positivity,fun y => ?_⟩
  rw [B,abs_le]
  constructor <;> linarith only [hg y,sq_nonneg (Mix.g μ y-1),sq_nonneg (Mix.g μ y+1),
    sq_nonneg (y-1),sq_nonneg (y+1),sq_nonneg y,sq_nonneg (Mix.g μ y)]

omit hp in
theorem A_meas (μ : Measure ℝ) [IsFiniteMeasure μ] : Measurable (A μ) :=
  (measurable_deriv _).add ((g_meas μ).mul ((g_meas μ).sub measurable_id))

omit hp in
theorem B_meas (μ : Measure ℝ) [IsFiniteMeasure μ] : Measurable (B μ) :=
  (g_meas μ).sub measurable_id
end MainPaper.Kernel
