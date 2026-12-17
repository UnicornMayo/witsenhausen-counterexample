import MOrderedGaussianOrder

/-! Proposition 3.1. The derivative of the fitted risk identifies the action law.
A constant difference between two fitted risks makes the two refitting gains
opposites. Their nonnegativity forces equality, and the kernel of the Gaussian
refitting operator contains no nonzero perturbation of total mass zero. -/

noncomputable section
namespace MainPaper.Rigid
open MeasureTheory AppendixA AppendixF

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A vanishing refitting gain identifies the two probability laws. -/
theorem action_eq_of_gain_zero (hν : Integrable (fun x => x^2) ν)
    (h : Mix.gain μ ν = 0) : μ = ν := by
  have hm := IsProbabilityMeasure.ne_zero μ
  have hn := IsProbabilityMeasure.ne_zero ν
  rw [Mix.refit hm hn hν] at h
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun y => div_nonneg (mul_nonneg (Mix.p_pos hm y).le (sq_nonneg _))
      (Mix.ratio_pos hm hn y).le) (Mix.refit_int hm hn hν)).mp h
  have hg : Mix.g ν = Mix.g μ := by
    apply Measure.eq_of_ae_eq (μ := volume) _ (Ordered.g_cont ν) (Ordered.g_cont μ)
    filter_upwards [hz] with y hy
    by_contra hne
    have hd : deriv (Mix.u μ ν) y ≠ 0 := by
      rw [(Mix.ratio_deriv hm hn y).deriv]
      exact mul_ne_zero (sub_ne_zero.mpr hne) (Mix.ratio_pos hm hn y).ne'
    exact (div_pos (mul_pos (Mix.p_pos hm y) (sq_pos_of_ne_zero hd))
      (Mix.ratio_pos hm hn y)).ne' hy
  have hker : Mix.signedU μ (ν.toSignedMeasure - μ.toSignedMeasure) = 0 := by
    funext y
    rw [Mix.difference_identity hm ν y, (Mix.ratio_deriv hm hn y).deriv,
      hg, sub_self, zero_mul, mul_zero, Pi.zero_apply]
  obtain ⟨c, hc⟩ := (Mix.kernel_iff hm _).mp hker
  have hu := congrArg (fun σ : SignedMeasure ℝ => σ Set.univ) hc
  simp only [_root_.sub_apply, _root_.smul_apply,
    Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, probReal_univ,
    smul_eq_mul, mul_one, sub_self] at hu
  rw [← hu, zero_smul] at hc
  exact Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp (sub_eq_zero.mp hc).symm

private theorem gain_nonneg (hν : Integrable (fun x => x^2) ν) : 0 ≤ Mix.gain μ ν := by
  have hm := IsProbabilityMeasure.ne_zero μ
  have hn := IsProbabilityMeasure.ne_zero ν
  rw [Mix.refit hm hn hν]
  exact integral_nonneg fun y => div_nonneg (mul_nonneg (Mix.p_pos hm y).le (sq_nonneg _))
    (Mix.ratio_pos hm hn y).le

/-- Equal derivatives of the fitted risks determine the same action distribution. -/
theorem action_eq (hμ : Integrable (fun x => x^2) μ) (hν : Integrable (fun x => x^2) ν)
    (h : ∀ s, deriv (risk (Mix.g μ)) s = deriv (risk (Mix.g ν)) s) : μ = ν := by
  have hm := Mix.estimator (IsProbabilityMeasure.ne_zero μ)
  have hn := Mix.estimator (IsProbabilityMeasure.ne_zero ν)
  have dm : Differentiable ℝ (risk (Mix.g μ)) := fun s => (hm.risk_diff s).differentiableAt
  have dn : Differentiable ℝ (risk (Mix.g ν)) := fun s => (hn.risk_diff s).differentiableAt
  let f := risk (Mix.g μ) - risk (Mix.g ν)
  have df (s : ℝ) : deriv f s = 0 := by
    unfold f
    rw [deriv_sub (dm s) (dn s), h, sub_self]
  have he : f = fun _ => f 0 := funext fun s => is_const_of_deriv_eq_zero (dm.sub dn) df s 0
  have hi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : Integrable (fun x => x^2) ρ) :
      (∫ s, risk (Mix.g μ) s ∂ρ) - (∫ s, risk (Mix.g ν) s ∂ρ) = f 0 := by
    have ha : Integrable (risk (Mix.g μ)) ρ := (Mix.joint_risk hm hρ).risk_int
    have hb : Integrable (risk (Mix.g ν)) ρ := (Mix.joint_risk hn hρ).risk_int
    rw [← integral_sub' ha hb]
    change (∫ s, f s ∂ρ) = f 0
    rw [he, integral_const, probReal_univ, one_smul]
  have hsum : Mix.gain μ ν + Mix.gain ν μ = 0 := by
    unfold Mix.gain
    linarith only [hi μ hμ, hi ν hν]
  apply action_eq_of_gain_zero hν
  linarith only [hsum, gain_nonneg (μ := μ) hν, gain_nonneg (μ := ν) hμ]

#print axioms action_eq
end MainPaper.Rigid
