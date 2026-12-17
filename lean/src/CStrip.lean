import LatticeShift

/-! Variable strip majorant. Generalizes the archived Fourier estimate
in LatticeShift, reusing its contour shift exactly. -/
noncomputable section
namespace GridTransfer
open Filter Real MeasureTheory Topology
open scoped FourierTransform

structure Strip where
  B : ℝ
  nonneg : 0 ≤ B
  R : ℝ
  Rpos : 0 < R
  F : ℂ → ℂ
  f : ℝ → ℝ
  real : ∀ x : ℝ, F x = (f x : ℂ)
  pos : ∀ x, 0 ≤ f x
  diff : ∀ z, |z.im| ≤ R → DifferentiableAt ℂ F z
  major : ∀ z, |z.im| ≤ R → ‖F z‖ ≤ B * f z.re
  decay : ∃ A : ℝ, 0 < A ∧ ∀ x, f x ≤ A / (1+x^2)

namespace Strip
variable (p : Strip)

lemma continuous : Continuous (fun x : ℝ => p.F x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (p.diff x (by simpa using p.Rpos.le)).continuousAt.comp
    Complex.continuous_ofReal.continuousAt

lemma integrable : Integrable p.f := by
  obtain ⟨A, _, hA⟩ := p.decay
  have hc : Continuous p.f := by
    have h := Complex.continuous_re.comp p.continuous
    simpa only [Function.comp_def, p.real, Complex.ofReal_re] using h
  apply (integrable_inv_one_add_sq.const_mul A).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (p.pos x), div_eq_mul_inv] using hA x

lemma decayO : Asymptotics.IsBigO (cocompact ℝ) (fun x : ℝ => p.F x)
    (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  obtain ⟨A, hp, hA⟩ := p.decay
  refine Asymptotics.IsBigO.of_bound A ?_
  have hne : ∀ᶠ x in cocompact ℝ, x ≠ 0 := isCompact_singleton.compl_mem_cocompact
  filter_upwards [hne] with x hx
  rw [p.real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.pos x),
    Real.rpow_neg (abs_nonneg x), Real.rpow_two, sq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  exact (hA x).trans (div_le_div_of_nonneg_left hp.le (by positivity) (by linarith))

theorem coefficient (w : ℝ) :
    ‖𝓕 (fun x : ℝ => p.F x) w‖ ≤ exp (-(2*π*p.R)*|w|) * p.B * (∫ x, p.f x) := by
  have hB := p.nonneg
  let s := if 0 ≤ w then -p.R else p.R
  have hs : |s| ≤ p.R := by unfold s; split <;> simp [abs_of_pos p.Rpos]
  have hw : 2*π*s*w = -(2*π*p.R)*|w| := by
    unfold s
    split
    · rw [abs_of_nonneg (by assumption)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  let G : ℂ → ℂ := fun z => Complex.exp ((-2 * (π:ℂ) * z * w) * Complex.I) * p.F z
  have ha : ∀ z : ℂ, |z.im| ≤ p.R → DifferentiableAt ℂ G z := by
    intro z hz
    unfold G
    exact DifferentiableAt.mul (by fun_prop) (p.diff z hz)
  have he : ∀ z : ℂ, |z.im| ≤ p.R →
      ‖G z‖ ≤ exp (2*π*z.im*w) * p.B * p.f z.re := by
    intro z hz
    have hr : ((-2 * (π:ℂ) * z * w) * Complex.I).re = 2*π*z.im*w := by simp
    unfold G
    rw [norm_mul, Complex.norm_exp, hr, mul_assoc _ p.B]
    exact mul_le_mul_of_nonneg_left (p.major z hz) (exp_pos _).le
  obtain ⟨A, _, hA⟩ := p.decay
  have hb : ∀ z : ℂ, |z.im| ≤ p.R →
      ‖G z‖ ≤ exp (2*π*p.R*|w|)*p.B*A / (1+z.re^2) := by
    intro z hz
    apply (he z hz).trans
    rw [mul_div_assoc]
    have hzw : z.im*w ≤ p.R*|w| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hz (abs_nonneg _)))
    have hex : exp (2*π*z.im*w) ≤ exp (2*π*p.R*|w|) := by
      rw [exp_le_exp, mul_assoc (2*π) z.im, mul_assoc (2*π) p.R]
      exact mul_le_mul_of_nonneg_left hzw (by positivity)
    exact mul_le_mul (by gcongr) (hA _) (p.pos _) (by positivity)
  have hi : ∀ t : ℝ, |t| ≤ p.R → Integrable (fun x : ℝ => G (x+t*Complex.I)) := by
    intro t ht
    have hc : Continuous (fun x : ℝ => G (x+t*Complex.I)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (ha (x+t*Complex.I) (by simpa using ht)).continuousAt.comp (f:=fun u : ℝ => (u:ℂ)+t*Complex.I)
        (show ContinuousAt (fun u : ℝ => (u:ℂ)+t*Complex.I) x by fun_prop)
    apply (p.integrable.const_mul (exp (2*π*t*w)*p.B)).mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa using he (x+t*Complex.I) (by simpa using ht)
  have hr : 𝓕 (fun x : ℝ => p.F x) w = ∫ x : ℝ, G x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp [G, smul_eq_mul]
  rw [hr, AppendixC.shift G hs ha hb hi, ← hw, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hi s hs).norm (p.integrable.const_mul _) fun x => by
      simpa using he (x+s*Complex.I) (by simpa using hs))

lemma zero : ‖𝓕 (fun x : ℝ => p.F x) 0‖ = ∫ x, p.f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp [p.real, integral_complex_ofReal, Real.norm_eq_abs, show 0 ≤ ∫ x, p.f x from integral_nonneg (show 0 ≤ p.f from p.pos)]

end Strip
end GridTransfer
