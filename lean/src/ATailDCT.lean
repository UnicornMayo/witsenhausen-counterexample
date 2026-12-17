import ATailLimit

noncomputable section
namespace AppendixA
open Real MeasureTheory Filter Topology Set
set_option maxHeartbeats 900000

namespace Tail
variable {ρ b : ℝ → ℝ}

def gauss (y : ℝ) := exp (-(1/4:ℝ)*y^2)
def K : ℝ := exp 5 / √(2*π)
theorem kpos : 0 < K := by unfold K; positivity
theorem gauss_pos (y : ℝ) : 0 < gauss y := exp_pos _

theorem cap_gauss {t : ℝ} (hs : Safe ρ b t) (y : ℝ) :
    cap t y * phi y ≤ K * gauss y := by
  have hu := hs.2.1
  unfold cap phi K gauss
  rw [← mul_div_assoc, div_mul_eq_mul_div, ← exp_add, ← exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (abs_nonneg y), sq_nonneg (|y|-4),sq_abs y]

theorem integrable_shape (h : TailMask ρ) {t : ℝ} (hs : Safe ρ b t) :
    Integrable (fun y => shape ρ b t y * phi y) volume := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul (32*K)).mono'
    ((meas_shape h b t).mul (show Measurable phi by unfold phi; fun_prop)).aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (nonneg h hs y) (phi_pos y).le)]
  change _ ≤ 32*K*gauss y
  nlinarith only [cap_gauss hs y,mul_le_mul_of_nonneg_right (bounds h hs y).1 (phi_pos y).le]

theorem scaled_small (h : TailMask ρ) {t : ℝ} (hs : Safe ρ b t) (y : ℝ)
    (hy : t*|y| ≤ 1) :
    ratio ρ b t y ≤ 16*exp 3*((y^2+1)*phi y / (1-ρ y)) := by
  have ht := hs.1
  have he : cap t y ≤ exp 3 := exp_le_exp.mpr (by linarith)
  have hg := gap h y
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (bounds h hs y).2 (phi_pos y).le) (sq_nonneg t))
  have hp := phi_pos y
  field_simp; exact he

theorem mmajorant (h : TailMask ρ) {ε : ℝ} (he : 0 < ε)
    (hg : ∀ y, |y| ≤ 1 → ε ≤ 1-ρ y) (y : ℝ) :
    (y^2+1)*phi y / (1-ρ y) ≤ 2*moment ρ y + phi y/ε := by
  have hb := gap h y
  have hp := phi_pos y
  unfold moment
  rw [add_mul, add_div,one_mul]
  by_cases hy : |y| ≤ 1
  · linarith [div_le_div_of_nonneg_left hp.le he (hg y hy),show 0 ≤ y^2*phi y/(1-ρ y) by positivity]
  · have h1 : 1 ≤ y^2 := by nlinarith [sq_abs y]
    have hh := div_le_div_of_nonneg_right (le_mul_of_one_le_left hp.le h1) hb.le
    linarith [show 0 ≤ phi y / ε by positivity]

theorem gauss_moment {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ => y^2 * exp (-a*y^2)) volume := by
  simpa only [rpow_two] using integrable_rpow_mul_exp_neg_mul_sq ha (s:=2) (by norm_num)

theorem int_phi : Integrable phi volume := by
  have he := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).div_const (√(2*π))
  convert he using 1
  ext y
  unfold phi
  congr 2
  ring

theorem finite (h : TailMask ρ) (hc : QuadraticChange b) (hm : Integrable (moment ρ) volume) :
    Tendsto (fun t => loss ρ (b t) t / t^2) (𝓝[>] 0) (𝓝 (∫ y, moment ρ y)) := by
  obtain ⟨ε,he,hg⟩ := h.away 1
  have i := ((((hm.const_mul 2).add (int_phi.div_const ε)).const_mul (16*exp 3))).add
    ((gauss_moment (a:=1/4) (by norm_num)).const_mul (32*K))
  have hlim : Tendsto (fun t => ∫ y, ratio ρ b t y) (𝓝[>] 0) (𝓝 (∫ y, moment ρ y)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun t => (meas_ratio h b t).aestronglyMeasurable) ?_ i
      (.of_forall (pointwise h hc))
    filter_upwards [safe h hc] with t hs
    filter_upwards with y
    rw [norm_eq_abs,abs_of_nonneg (ratio_nonneg h hs y)]
    change _ ≤ 16*exp 3*(2*moment ρ y+phi y/ε)+32*K*(y^2*gauss y)
    have hp := phi_pos y
    have hk := kpos
    have ha := gauss_pos y
    have hm' := moment_nonneg h y
    by_cases hy : t*|y| ≤ 1
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact (scaled_small h hs y hy).trans
        (mul_le_mul_of_nonneg_left (mmajorant h he hg y) (by positivity))
    · apply le_add_of_nonneg_of_le (by positivity)
      have hv : 1 ≤ t^2*y^2 := by
        rw [← sq_abs y,← mul_pow]
        nlinarith
      have ht := hs.1
      unfold ratio
      apply (div_le_iff₀ (by positivity : 0 < t^2)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right (bounds h hs y).1 hp.le,cap_gauss hs y,
        mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ K*gauss y)]
  apply hlim.congr
  intro t
  exact integral_div (t^2) _

theorem infinite (h : TailMask ρ) (hc : QuadraticChange b) (hm : ¬ Integrable (moment ρ) volume) :
    Tendsto (fun t => ENNReal.ofReal (loss ρ (b t) t / t^2)) (𝓝[>] 0) (𝓝 ⊤) := by
  have hh : (∫⁻ y, ENNReal.ofReal (moment ρ y)) = ⊤ := by
    by_contra hp
    exact hm ⟨(meas_moment h).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall (moment_nonneg h))).mpr (lt_top_iff_ne_top.mpr hp)⟩
  have he : Tendsto (fun t => ∫⁻ y, ENNReal.ofReal (ratio ρ b t y)) (𝓝[>] 0) (𝓝 ⊤) := by
    apply tendsto_of_le_liminf_of_limsup_le _ le_top
    rw [← hh]
    refine le_of_eq_of_le ?_ (lintegral_liminf_le' (μ:=volume) (u:=𝓝[>] (0:ℝ))
      (f:=fun t y => ENNReal.ofReal (ratio ρ b t y))
      (fun t => (meas_ratio h b t).ennreal_ofReal.aemeasurable))
    exact lintegral_congr (fun y => (ENNReal.tendsto_ofReal (pointwise h hc y)).liminf_eq.symm)
  apply he.congr'
  filter_upwards [safe h hc] with t hs
  rw [← ofReal_integral_eq_lintegral_ofReal
        (show Integrable (ratio ρ b t) volume from (integrable_shape h hs).div_const _)
        (.of_forall (ratio_nonneg h hs))]
  exact congrArg ENNReal.ofReal (integral_div (t^2) _)
end Tail

open Tail

/-- The normalized loss has its stated extended-real limit, including divergent moments. -/
theorem translation_limit {ρ b : ℝ → ℝ} (h : TailMask ρ) (hc : QuadraticChange b) :
    Tendsto (fun t => ENNReal.ofReal (loss ρ (b t) t / t^2)) (𝓝[>] 0)
      (𝓝 (∫⁻ y, ENNReal.ofReal (y^2 * phi y / (1-ρ y)))) := by
  change Tendsto _ _ (𝓝 (∫⁻ y, ENNReal.ofReal (moment ρ y)))
  by_cases hm : Integrable (moment ρ) volume
  · rw [← ofReal_integral_eq_lintegral_ofReal hm (.of_forall (moment_nonneg h))]
    exact ENNReal.tendsto_ofReal (Tail.finite h hc hm)
  · have hx : (∫⁻ y, ENNReal.ofReal (moment ρ y)) = ⊤ := by
      by_contra hp
      exact hm ⟨(meas_moment h).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (.of_forall (moment_nonneg h))).mpr (lt_top_iff_ne_top.mpr hp)⟩
    change Tendsto _ _ (𝓝 (∫⁻ y, ENNReal.ofReal (moment ρ y)))
    rw [hx]
    exact Tail.infinite h hc hm
#print axioms translation_limit
end AppendixA
