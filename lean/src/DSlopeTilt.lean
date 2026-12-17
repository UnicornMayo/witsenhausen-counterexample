import DSlopeMoments

/-! A comparison at two observations for any bounded action law.
The normalizing constants are handled by integrating the likelihood
cross-product inequality once. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA
set_option maxHeartbeats 1600000

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {S g : ℝ → ℝ}
  {a b y y' : ℝ}

theorem cross_ratio {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hy : |y-y'| ≤ b-a) :
    phi (y-u)*phi (y'-v) ≤ exp ((b-a)^2)*(phi (y'-u)*phi (y-v)) := by
  have h : (y-y')*(u-v) ≤ (b-a)^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,pow_two]
    exact mul_le_mul hy (abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩)
      (abs_nonneg _) ((abs_nonneg _).trans hy)
  unfold phi
  rw [div_mul_div_comm,div_mul_div_comm,← mul_div_assoc,← exp_add,← exp_add,← exp_add]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [h])) (by positivity)

theorem ratio (h : Band ν S a b) (hy : |y-y'| ≤ b-a) {x : ℝ} (hx : S x ∈ Icc a b) :
    lk S y x/den ν S y ≤ exp ((b-a)^2)*(lk S y' x/den ν S y') := by
  rw [← mul_div_assoc,div_le_div_iff₀ (den_pos h.measurable y) (den_pos h.measurable y'),
    den,den,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae ((lk_int h.measurable _).const_mul _)
    ((lk_int h.measurable _).const_mul _)
  filter_upwards [h.support] with t ht
  rw [mul_assoc]
  exact cross_ratio hx ht hy

theorem posterior_eq (hs : Measurable S) (y : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂posterior ν S y) = ∫ x, lk S y x/den ν S y*f x ∂ν := by
  rw [posterior_integral hs,← integral_div]
  congr 1
  ext x
  ring

theorem integrable_weighted (hs : Measurable S) (y : ℝ) {f : ℝ → ℝ}
    (hi : Integrable f (posterior ν S y)) :
    Integrable (fun x => lk S y x/den ν S y*f x) ν := by
  apply ((weighted_int hs y hi).div_const (den ν S y)).congr
  exact Filter.Eventually.of_forall fun x => by dsimp; ring

theorem Fitted.var_tilt (hf : Fitted ν S g) (h : Band ν S a b) (hy : |y-y'| ≤ b-a) :
    variance ν S g y ≤ exp ((b-a)^2)*variance ν S g y' := by
  have hi (z : ℝ) : Integrable (fun x => (S x-g y')^2) (posterior ν S z) := by
    let _ := post_prob (ν:=ν) hf.measurable z
    exact (h.post z).int (f:=fun u => (u-g y')^2) (by fun_prop)
  apply le_trans (le_add_of_nonneg_right (sq_nonneg (g y-g y')))
  rw [← hf.square h y (g y'),variance,posterior_eq hf.measurable,posterior_eq hf.measurable,
    ← integral_const_mul]
  apply integral_mono_ae (integrable_weighted hf.measurable _ (hi _))
    ((integrable_weighted hf.measurable _ (hi _)).const_mul _)
  filter_upwards [h.support] with x hx
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ratio h hy hx) (sq_nonneg _)

#print axioms Fitted.var_tilt
end AppendixD.Bayes
