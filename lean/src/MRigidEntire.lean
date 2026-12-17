import MKernelDerivative
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Complex continuation of the risk derivative. The modulus of a shifted
Gaussian contributes a constant depending on the imaginary shift. Its first
derivative is controlled by the first two real Hermite kernels. -/
noncomputable section
namespace MainPaper.Rigid
open MeasureTheory Filter AppendixA AppendixF AppendixE.Series MainPaper.Kernel

private def integrand (f : ℝ → ℝ) (z : ℂ) (y : ℝ) :=
  (f y : ℂ) * (Complex.exp (-((y : ℂ) - z)^2 / 2) / (Real.sqrt (2 * Real.pi) : ℂ))

private theorem norm_integrand (f : ℝ → ℝ) (z : ℂ) (y : ℝ) :
    ‖integrand f z y‖ = ‖f y * ψ 0 (y - z.re)‖ * Real.exp (z.im^2 / 2) := by
  have he : (-((y : ℂ) - z)^2 / 2).re = -(y-z.re)^2 / 2 + z.im^2 / 2 := by
    simp only [div_eq_mul_inv, pow_two, Complex.mul_re, Complex.neg_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.neg_im,
      Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.normSq_ofNat]
    ring
  rw [integrand, norm_mul, norm_div, Complex.norm_exp, he, Real.exp_add,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, abs_mul, ψ, H,
    mul_one, abs_of_pos (phi_pos _)]
  unfold phi
  ring

private theorem integrand_deriv (f : ℝ → ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt (fun u ↦ integrand f u y) (integrand f z y * ((y : ℂ) - z)) z := by
  have h := ((((((hasDerivAt_id' z).const_sub (y : ℂ)).pow 2).neg.div_const 2).cexp
    ).div_const (Real.sqrt (2 * Real.pi) : ℂ)).const_mul (f y : ℂ)
  exact h.congr_deriv (by simp only [integrand, Pi.neg_apply, Pi.pow_apply]; ring)

private theorem integrand_meas {f : ℝ → ℝ} (hf : Measurable f) (z : ℂ) :
    Measurable (integrand f z) := by
  unfold integrand
  exact (Complex.measurable_ofReal.comp hf).mul (by fun_prop)

private theorem integrand_bound {f : ℝ → ℝ}
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C*(1+x^2)) (s : ℂ) :
    ∃ D : ℝ, ∀ y : ℝ, ∀ z ∈ Metric.ball s 1,
      ‖integrand f z y * ((y : ℂ) - z)‖ ≤ D * (1+y^2)⁻¹ := by
  obtain ⟨C,hC⟩ := conv_bound hb 0 s.re
  obtain ⟨B,hB⟩ := conv_bound hb 1 s.re
  let M := ‖s‖+1
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨(B+C*M)*Real.exp (M^2/2), fun y z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hzr : z.re ∈ Metric.ball s.re 1 := by
    rw [Metric.mem_ball, Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans_lt hz
  have hzi : |z.im| ≤ M := (Complex.abs_im_le_norm _).trans (by
    unfold M
    linarith only [hz, norm_sub_norm_le z s])
  have hyz : ‖(y : ℂ)-z‖ ≤ |y-z.re| + M := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simpa only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_sub, abs_neg] using add_le_add_right hzi |y-z.re|
  have hexp : Real.exp (z.im^2/2) ≤ Real.exp (M^2/2) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hzi 2
    rw [sq_abs] at h
    exact Real.exp_le_exp.mpr (by linarith)
  have hstep : ‖f y * ψ 0 (y - z.re)‖ * |y-z.re| = ‖f y * ψ 1 (y-z.re)‖ := by
    simp only [ψ, H, mul_one, Real.norm_eq_abs, abs_mul, mul_assoc]
  rw [norm_mul, norm_integrand]
  calc
    _ ≤ ‖f y * ψ 0 (y - z.re)‖ * Real.exp (M^2/2) * (|y-z.re| + M) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) hyz
        (norm_nonneg _) (by positivity)
    _ = (‖f y * ψ 0 (y - z.re)‖ * |y-z.re| + ‖f y * ψ 0 (y - z.re)‖ * M) *
          Real.exp (M^2/2) := by ring
    _ ≤ (B * (1+y^2)⁻¹ + C * (1+y^2)⁻¹ * M) * Real.exp (M^2/2) := by
      rw [hstep]
      exact mul_le_mul_of_nonneg_right (add_le_add (hB y _ hzr)
        (mul_le_mul_of_nonneg_right (hC y _ hzr) hM)) (Real.exp_pos _).le
    _ = _ := by ring

private def convolve (f : ℝ → ℝ) (z : ℂ) := ∫ y, integrand f z y

private theorem convolve_entire {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C*(1+x^2)) :
    Differentiable ℂ (convolve f) := by
  intro s
  obtain ⟨D,hD⟩ := integrand_bound hb s
  have hi : Integrable (integrand f s) := by
    apply ((conv_int hf hb 0 s.re).norm.mul_const (Real.exp (s.im^2 / 2))).mono'
      (integrand_meas hf s).aestronglyMeasurable
    exact ae_of_all _ fun y ↦ (norm_integrand f s y).le
  have hm : Measurable (fun y : ℝ ↦ integrand f s y * ((y : ℂ)-s)) :=
    (integrand_meas hf s).mul (Complex.measurable_ofReal.sub_const s)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := integrand f)
    (F' := fun z y ↦ integrand f z y * ((y : ℂ) - z))
    (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun z ↦ (integrand_meas hf z).aestronglyMeasurable)
    hi hm.aestronglyMeasurable (ae_of_all _ hD)
    (integrable_inv_one_add_sq.const_mul D)
    (ae_of_all _ fun y z _ ↦ integrand_deriv f z y)).2.differentiableAt

private theorem convolve_real (f : ℝ → ℝ) (s : ℝ) :
    convolve f (s : ℂ) = (conv f 0 s : ℂ) := by
  rw [convolve, conv, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with y
  simp [integrand, ψ, H, phi, Complex.ofReal_exp]

/-- The Gaussian risk derivative of a fitted estimator is the restriction
of an entire function, with no moment condition on its input law. -/
theorem entire_derivative {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℝ, f (s : ℂ) = Complex.ofReal (deriv (risk (Mix.g μ)) s) := by
  have hp := IsProbabilityMeasure.ne_zero μ
  let F := fun z : ℂ ↦ convolve (A μ) z - z * convolve (B μ) z
  have hF : Differentiable ℂ F :=
    (convolve_entire (A_meas μ) (A_growth hp)).sub
      (differentiable_id.mul (convolve_entire (B_meas μ) (B_growth hp)))
  have hr : risk (Mix.g μ) = term μ 0 := by
    simpa only [iteratedDeriv_zero] using all_derivatives hp 0
  have he : (fun s : ℝ ↦ F (s : ℂ)) = (fun s : ℝ ↦ (risk (Mix.g μ) s : ℂ)) := by
    funext s
    simp [F, convolve_real, hr, term]
  refine ⟨deriv F, hF.deriv, fun s ↦ ?_⟩
  have hd := (hF (s : ℂ)).hasDerivAt.comp_ofReal
  rw [he] at hd
  have h : DifferentiableAt ℝ (risk (Mix.g μ)) s := by
    rw [hr]
    exact (term_step hp 0 s).differentiableAt
  exact hd.unique h.hasDerivAt.ofReal_comp

#print axioms entire_derivative

end MainPaper.Rigid

