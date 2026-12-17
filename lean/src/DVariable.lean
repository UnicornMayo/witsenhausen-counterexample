import DSlopeComplete

/-! The tilted Gaussian law for any λ ≥ 5/4. -/
noncomputable section
namespace AppendixD.Variable
open Real Set MeasureTheory AppendixA Bayes
set_option maxHeartbeats 1600000

def q (r z : ℝ) := z^2 + (r-1)
def D (r z : ℝ) := z + 2*z / q r z
def tilt (r z : ℝ) := r⁻¹ * q r z * phi z
def μ (r : ℝ) := (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (tilt r z))
variable {r : ℝ}

lemma qpos (hr : 5/4 ≤ r) (z : ℝ) : 0 < q r z := by
  unfold q
  linarith [sq_nonneg z]

theorem increasing (hr : 5/4 ≤ r) : Monotone (D r) := by
  intro x y h
  have he := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (x*y+r-2)^2+(r-1)*(y-x)^2+(4*r-5) from
      add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))) (by linarith))
  have hx := qpos hr x
  have hy := qpos hr y
  have gx := div_mul_cancel₀ (2*x) hx.ne'
  have gy := div_mul_cancel₀ (2*y) hy.ne'
  apply le_of_mul_le_mul_right _ (mul_pos hx hy)
  have g₁ := congrArg (fun u => u*q r y) gx
  have g₂ := congrArg (fun u => u*q r x) gy
  unfold D
  unfold q at g₁ g₂ ⊢
  linarith only [he,g₁,g₂]

lemma tilt_pos (hr : 5/4 ≤ r) (z : ℝ) : 0 < tilt r z :=
  mul_pos (mul_pos (inv_pos.mpr (by linarith)) (qpos hr z)) (phi_pos _)

lemma meas (r : ℝ) : Measurable (fun z => ENNReal.ofReal (tilt r z)) := by
  unfold tilt q phi
  fun_prop

lemma expectation (hr : 5/4 ≤ r) (f : ℝ → ℝ) :
    r * (∫ z, f z ∂μ r) = ∫ z, q r z * f z * phi z := by
  unfold μ
  rw [integral_withDensity_eq_integral_toReal_smul (meas r)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)), ← integral_const_mul]
  simp only [ENNReal.toReal_ofReal (tilt_pos hr _).le,smul_eq_mul]
  have hp : 0 < r := by linarith
  congr 1
  ext z
  unfold tilt
  field_simp

lemma int (hr : 5/4 ≤ r) (f : ℝ → ℝ)
    (h : Integrable (fun z => q r z * f z * phi z) volume) : Integrable f (μ r) := by
  apply (integrable_withDensity_iff_integrable_smul' (meas r)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  simp only [ENNReal.toReal_ofReal (tilt_pos hr _).le,smul_eq_mul]
  apply (h.const_mul r⁻¹).congr
  exact Filter.Eventually.of_forall fun z => by unfold tilt; ring

lemma prob (hr : 5/4 ≤ r) : IsProbabilityMeasure (μ r) := by
  have h := expectation hr (fun _ => 1)
  have he : (fun z => q r z * 1 * phi z) =
      fun z => z^2 * phi z + (r-1)*phi z := by ext z; unfold q; ring
  rw [integral_const,smul_eq_mul,mul_one,he,integral_add (int_moment 2) (Tail.int_phi.const_mul _),
    integral_const_mul,phi_integral,← noise_int (fun z => z^2),noise_sq] at h
  constructor
  rw [← ENNReal.toReal_eq_one_iff]
  change (μ r).real univ = 1
  exact mul_left_cancel₀ (show r ≠ 0 by linarith) (by linarith)

lemma reflection (r : ℝ) : MeasurePreserving (fun z : ℝ => -z) (μ r) (μ r) := by
  refine ⟨measurable_neg,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs]
  unfold μ
  rw [withDensity_apply _ (measurable_neg hs),withDensity_apply _ hs]
  have h := setLIntegral_map (μ := (volume : Measure ℝ)) hs (meas r) measurable_neg
  rw [Measure.map_neg_eq_self] at h
  simpa [tilt,q,phi] using h.symm

lemma sq_int (hr : 5/4 ≤ r) : Integrable (fun z => z^2) (μ r) := by
  apply int hr
  apply ((int_moment 4).add ((int_moment 2).const_mul (r-1))).congr
  exact Filter.Eventually.of_forall fun z => by simp only [Pi.add_apply,q]; ring

lemma Dsq (hr : 5/4 ≤ r) : Integrable (fun z => (D r z)^2) (μ r) := by
  apply ((sq_int hr).const_mul 81).mono' ((increasing hr).measurable.pow_const _).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hq : 1/4 ≤ q r z := by unfold q; linarith [sq_nonneg z]
  have hc : 1 + 2/q r z ≤ 9 := by
    have h : 2/q r z ≤ 8 := (div_le_iff₀ (qpos hr z)).mpr (by linarith)
    linarith
  have hp := qpos hr z
  rw [show D r z = (1+2/q r z)*z by unfold D; field_simp, mul_pow]
  exact mul_le_mul_of_nonneg_right (by
    have h := pow_le_pow_left₀ (by positivity) hc 2
    norm_num at h
    exact h) (sq_nonneg _)

lemma Dint (hr : 5/4 ≤ r) : Integrable (D r) (μ r) := by
  let _ := prob hr
  apply ((Dsq hr).add (integrable_const (1:ℝ))).mono' (increasing hr).measurable.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [Real.norm_eq_abs,Pi.add_apply,abs_le]
  constructor <;> nlinarith [sq_nonneg (D r z-1),sq_nonneg (D r z+1)]
end AppendixD.Variable
