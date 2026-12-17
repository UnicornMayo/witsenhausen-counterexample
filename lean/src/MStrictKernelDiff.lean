import MStrictKernelBound
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The derivative kernel varies continuously in the observation Hilbert
space. Pairing with any fixed vector commutes with differentiation. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory Real AppendixA AppendixF Filter Topology
set_option maxHeartbeats 1800000
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem K_deriv (μ : Measure ℝ) (s y : ℝ) :
    HasDerivAt (fun t => K μ t y) (K' μ s y) s := by
  have h := ((((((hasDerivAt_id' s).const_sub y).pow 2).neg).div_const 2).exp).div_const
    (√(2*π))
  convert ((hasDerivAt_id' s).sub_const (Mix.g μ y)).mul h using 1 <;> try rfl
  unfold K' phi
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

theorem inner_kernel (hp : μ ≠ 0) (g : Hilb μ) (s : ℝ) :
    inner ℝ g (kernel hp s) = ∫ y, g y * K μ s y ∂obs μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernel_ae hp s] with y hy
  rw [Real.inner_apply, hy, mul_comm]

theorem inner_kernel' (hp : μ ≠ 0) (g : Hilb μ) (s : ℝ) :
    inner ℝ g (kernel' hp s) = ∫ y, g y * K' μ s y ∂obs μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernel'_ae hp s] with y hy
  rw [Real.inner_apply, hy, mul_comm]

private theorem within_bound (s : ℝ) : {x : ℝ | |x| ≤ |s| + 1} ∈ 𝓝 s :=
  Filter.mem_of_superset (continuous_abs.continuousAt (Iio_mem_nhds (by linarith : |s| < |s| + 1)))
    (fun x h => (show |x| < |s| + 1 from h).le)

theorem inner_kernel_deriv (hp : μ ≠ 0) (g : Hilb μ) (s : ℝ) :
    HasDerivAt (fun t => inner ℝ g (kernel hp t)) (inner ℝ g (kernel' hp s)) s := by
  obtain ⟨b,hb,h⟩ := kernel_bound hp (show 0 ≤ |s| + 1 by positivity)
  simp_rw [inner_kernel hp, inner_kernel' hp]
  have hi (t : ℝ) := (Lp.memLp g).integrable_mul (K_mem hp t)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t y => g y * K μ t y) (F':=fun t y => g y * K' μ t y) (within_bound s)
    (.of_forall fun t => (hi t).aestronglyMeasurable) (hi s)
    ((Lp.memLp g).integrable_mul (K'_mem hp s)).aestronglyMeasurable ?_
    ((Lp.memLp g).norm.integrable_mul hb) ?_).2
  · refine ae_of_all _ fun y t ht => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h t ht y).2.1 (norm_nonneg _)
  exact ae_of_all _ fun y t _ => (K_deriv μ t y).const_mul (g y)

private theorem dist_sq (hp : μ ≠ 0) (s t : ℝ) :
    ‖kernel' hp t - kernel' hp s‖^2 = ∫ y, (K' μ t y - K' μ s y)^2 ∂obs μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (kernel' hp t) (kernel' hp s), kernel'_ae hp t,
    kernel'_ae hp s] with y hy ht hs
  simp only [hy, Pi.sub_apply, ht, hs, Real.inner_apply, sq]

theorem kernel'_continuous (hp : μ ≠ 0) : Continuous (kernel' hp) := by
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨b,hb,h⟩ := kernel_bound hp (show 0 ≤ |s| + 1 by positivity)
  let F := fun t y => (K' μ t y - K' μ s y)^2
  have hs : |s| ≤ |s| + 1 := by linarith
  have hm (t : ℝ) : Measurable (F t) := ((K'_meas μ t).sub (K'_meas μ s)).pow_const 2
  have hlim : Tendsto (fun t => ∫ y, F t y ∂obs μ) (𝓝 s) (𝓝 (∫ y, F s y ∂obs μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => (2*b y)^2)
      (.of_forall fun t => (hm t).aestronglyMeasurable) _ ((hb.const_mul 2).integrable_sq)
    · exact ae_of_all _ fun y => (show Continuous (fun t => F t y) by
        unfold F K' phi; fun_prop).continuousAt
    filter_upwards [within_bound s] with t ht
    refine ae_of_all _ fun y => ?_
    change ‖(K' μ t y - K' μ s y)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    rw [← Real.norm_eq_abs, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h t ht y).2.1 (h s hs y).2.1)
  have hz : (∫ y, F s y ∂obs μ) = 0 := by simp [F]
  rw [hz] at hlim
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t => ‖kernel' hp t - kernel' hp s‖^2) (𝓝 s) (𝓝 0) := by
    simp_rw [dist_sq]
    exact hlim
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

theorem kernel'_compact (hp : μ ≠ 0) {I : Set ℝ} (hI : IsCompact I) :
    IsCompact (kernel' hp '' I) := hI.image (kernel'_continuous hp)

#print axioms inner_kernel
#print axioms inner_kernel'
#print axioms inner_kernel_deriv
#print axioms kernel'_continuous
#print axioms kernel'_compact
end MainPaper.Strict
