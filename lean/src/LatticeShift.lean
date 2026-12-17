import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

noncomputable section
namespace AppendixC
open Filter Real MeasureTheory Topology
open scoped FourierTransform

private lemma inside {s R y : ℝ} (hs : |s| ≤ R) (hy : y ∈ Set.uIcc 0 s) : |y| ≤ R := by
  rw [Set.mem_uIcc] at hy
  rw [abs_le] at hs ⊢
  rcases hy with h|h <;> constructor <;> linarith

private lemma vertical (G : ℂ → ℂ) {R B s : ℝ} (hs : |s| ≤ R)
    (hb : ∀ z : ℂ, |z.im| ≤ R → ‖G z‖ ≤ B / (1+z.re^2))
    (a : ℝ → ℝ) (ha : ∀ x, (a x)^2 = x^2) :
    Tendsto (fun T : ℝ => ∫ y : ℝ in 0..s, G (a T + y*Complex.I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun x : ℝ => 1 + x^2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num))
  have ht' : Tendsto (fun x : ℝ => B / (1+x^2) * |s-0|) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_const_nhds (x:=B)).div_atTop ht).mul_const |s-0|
  refine squeeze_zero (fun _ => norm_nonneg _) (fun T => ?_) ht'
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hy' := inside hs (Set.uIoc_subset_uIcc hy)
  simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, ha] using
    hb (a T + y*Complex.I) (by simpa using hy')

theorem shift (G : ℂ → ℂ) {R B s : ℝ} (hs : |s| ≤ R)
    (ha : ∀ z : ℂ, |z.im| ≤ R → DifferentiableAt ℂ G z)
    (hb : ∀ z : ℂ, |z.im| ≤ R → ‖G z‖ ≤ B / (1+z.re^2))
    (hi : ∀ t : ℝ, |t| ≤ R → Integrable (fun x : ℝ => G (x+t*Complex.I))) :
    (∫ x : ℝ, G x) = ∫ x : ℝ, G (x+s*Complex.I) := by
  have h0 : Integrable (fun x : ℝ => G x) := by simpa using hi 0 (by simpa using (abs_nonneg s).trans hs)
  have ht := intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have hu := intervalIntegral_tendsto_integral (hi s hs) tendsto_neg_atTop_atBot tendsto_id
  have hv := (vertical G hs hb (fun t => t) (fun _ => rfl)).const_mul Complex.I
  have hw := (vertical G hs hb (fun t => -t) (fun t => neg_sq t)).const_mul Complex.I
  have lim := ((ht.sub hu).add hv).sub hw
  have eq : (∫ x : ℝ, G x) - (∫ x : ℝ, G (x+s*Complex.I)) +
      Complex.I * 0 - Complex.I * 0 = 0 := by
    refine tendsto_nhds_unique lim ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun T => ?_)
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G (-T)
      (T+s*Complex.I) (by
        intro z hz
        have hm : z.im ∈ Set.uIcc 0 s := by simpa using (Complex.mem_reProdIm.mp hz).2
        exact (ha z (inside hs hm)).differentiableWithinAt)
    simpa [smul_eq_mul] using h.symm
  simpa [sub_eq_zero] using eq

structure Strip where
  R : ℝ
  Rpos : 0 < R
  F : ℂ → ℂ
  f : ℝ → ℝ
  real : ∀ x : ℝ, F x = (f x : ℂ)
  pos : ∀ x, 0 ≤ f x
  diff : ∀ z, |z.im| ≤ R → DifferentiableAt ℂ F z
  major : ∀ z, |z.im| ≤ R → ‖F z‖ ≤ (7/2) * f z.re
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
    ‖𝓕 (fun x : ℝ => p.F x) w‖ ≤ exp (-(2*π*p.R)*|w|) * (7/2) * (∫ x, p.f x) := by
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
      ‖G z‖ ≤ exp (2*π*z.im*w) * (7/2) * p.f z.re := by
    intro z hz
    have hr : ((-2 * (π:ℂ) * z * w) * Complex.I).re = 2*π*z.im*w := by simp
    unfold G
    rw [norm_mul, Complex.norm_exp, hr, mul_assoc _ (7/2)]
    exact mul_le_mul_of_nonneg_left (p.major z hz) (exp_pos _).le
  obtain ⟨A, _, hA⟩ := p.decay
  have hb : ∀ z : ℂ, |z.im| ≤ p.R →
      ‖G z‖ ≤ exp (2*π*p.R*|w|)*(7/2)*A / (1+z.re^2) := by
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
    apply (p.integrable.const_mul (exp (2*π*t*w)*(7/2))).mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa using he (x+t*Complex.I) (by simpa using ht)
  have hr : 𝓕 (fun x : ℝ => p.F x) w = ∫ x : ℝ, G x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp [G, smul_eq_mul]
  rw [hr, shift G hs ha hb hi, ← hw, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hi s hs).norm (p.integrable.const_mul _) fun x => by
      simpa using he (x+s*Complex.I) (by simpa using hs))

lemma zero : ‖𝓕 (fun x : ℝ => p.F x) 0‖ = ∫ x, p.f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp [p.real, integral_complex_ofReal, Real.norm_eq_abs, show 0 ≤ ∫ x, p.f x from integral_nonneg (show 0 ≤ p.f from p.pos)]

end Strip
end AppendixC
