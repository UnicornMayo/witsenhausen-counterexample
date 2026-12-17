import DWeights

/-! Conditional first moments on the two sides of a retained branch. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
variable {a b r c t A B L U y R M : ℝ}

theorem positive_test (hy : 7.50 ≤ y) (ha : a ≤ -2.08) (hr : 0 ≤ r) (hb : r ≤ 4.40) :
    test (fun x => max x 0) 0.73 (wt y) a r ≤ 0 := by
  have hf : Continuous (fun x : ℝ => (max x 0-0.73)*wt 7.50 x) := by unfold wt; fun_prop
  have he : (∫ x in Icc a 4.40, (max x 0-0.73)*wt 7.50 x) ≤ 0 := by
    rw [parts hf ha (by norm_num)]
    refine add_nonpos (setIntegral_nonpos measurableSet_Icc ?_) positive_weight
    intro x hx
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (max_le (by linarith [hx.2]) (by norm_num))) (exp_pos _).le
  have ht := truncate hf (t:=0.73) (by linarith : a ≤ r) hb (fun x _ => by
    rcases le_or_gt x 0.73 with hx|hx
    · exact Or.inl (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (max_le hx (by norm_num))) (exp_pos _).le)
    exact Or.inr hx) (fun x hx => mul_nonneg
      (sub_nonneg.mpr (hx.1.trans (le_max_left ..))) (exp_pos _).le) he
  apply transfer hf (by unfold wt; fun_prop) (exp_pos ((7.50-y)/25*0.73)).le _ ht
  intro x _
  change (max x 0-0.73)*wt y x ≤ exp _ * ((max x 0-0.73)*wt 7.50 x)
  rw [mul_left_comm,wt,wt,← exp_add]
  rcases le_total x 0.73 with hx|hx
  · exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr
      (by linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hx)]))
        (sub_nonpos.mpr (max_le hx (by norm_num)))
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hx)]))
      (sub_nonneg.mpr (hx.trans (le_max_left ..)))

private theorem weight_primitive (hc : 0 < c) (hr : 0 ≤ R)
    (he : (1+c*M)*exp (-(c*R)) ≤ 1-c*(R-M)) :
    (∫ x in Icc 0 R, (x-M)*exp (c*x)) ≤ 0 := by
  let f (x : ℝ) := (c*(x-M)-1)*exp (c*x)/c^2
  have hf (x : ℝ) : HasDerivAt f ((x-M)*exp (c*x)) x := by
    have v := hasDerivAt_id' x
    exact (((((v.sub_const M).const_mul c).sub_const 1).mul
      (v.const_mul c).exp).div_const _).congr_deriv (by field_simp; ring)
  have hj : Continuous (fun x => (x-M)*exp (c*x)) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (hj.intervalIntegrable _ _),sub_nonpos]
  unfold f
  rw [mul_zero,exp_zero]
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at he
  exact div_le_div_of_nonneg_right (by linarith only [he]) (sq_nonneg _)

theorem inner_weight :
    (∫ x : ℝ in Icc 0 4.19, (x-2.53)*exp (0.30*x)) ≤ 0 := by
  apply weight_primitive (by norm_num) (by norm_num)
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 1+0.30*2.53)]
  apply exp_ceiling <;> norm_num [AppendixD.Tilt.P7]

theorem outer_weight :
    (∫ x : ℝ in Icc 0 4.35, (x-3.42)*exp (1.01*x)) ≤ 0 := by
  apply weight_primitive (by norm_num) (by norm_num)
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 1+1.01*3.42)]
  apply exp_ceiling <;> norm_num [AppendixD.Tilt.P7]

theorem flat_weight :
    (∫ x : ℝ in Icc 0 4.19, (x-2.095)*exp (0*x)) ≤ 0 := by
  simp only [zero_mul,exp_zero,mul_one]
  apply le_of_eq
  refine (AppendixD.Tilt.eval_int [-2.095,1] ?_ (by norm_num)).trans ?_
  · intro x; norm_num [AppendixD.Tilt.value]; ring
  norm_num [AppendixD.Tilt.primitive]

def momentP (L U y : ℝ) := ∫ x, max (x-y) 0 ∂group L U
def momentN (L U y : ℝ) := ∫ x, max (y-x) 0 ∂group L U

theorem interior_moments (hy : |y| ≤ 7.50) (hl : L < y) (hu : y < U)
    (ha : y-L ≤ 4.19) (hb : U-y ≤ 4.19) :
    momentN L U y ≤ 2.53 ∧ momentP L U y ≤ 2.53 ∧ (0 ≤ y → momentP L U y ≤ 2.095) := by
  have hp := abs_le.mp hy
  have ht := test_le (y:=y) (a:=L-y) (b:=U-y)
    (p:=fun x => max (-x) 0) (by fun_prop) (hl.trans hu) (by ring) (by ring)
    (side_neg (by linarith) (by linarith) (by linarith) (by norm_num) (by linarith) inner_weight)
  refine ⟨by simpa only [neg_sub,momentN] using ht,?_,?_⟩
  · exact test_le (y:=y) (a:=L-y) (b:=U-y) (p:=fun x => max x 0) (by fun_prop)
      (hl.trans hu) (by ring) (by ring)
      (side (by linarith) (by linarith) (by linarith) (by norm_num) hb inner_weight)
  intro h
  exact test_le (y:=y) (a:=L-y) (b:=U-y) (p:=fun x => max x 0) (by fun_prop)
    (hl.trans hu) (by ring) (by ring)
    (side (by linarith) (by linarith) (by linarith) (by norm_num) hb flat_weight)

theorem exterior_moments (hy : 7.50 ≤ y) (hy' : y ≤ 25.22)
    (ha : 2.08 ≤ y-L) (hb : y-L ≤ 4.35) (hc : y < U) (hd : U-y ≤ 4.40) :
    momentN L U y ≤ 3.42 ∧ momentP L U y ≤ 0.73 := by
  have h : L < U := by linarith
  have ht := test_le (y:=y) (a:=L-y) (b:=U-y)
    (p:=fun x => max (-x) 0) (by fun_prop) h (by ring) (by ring)
    (side_neg (by linarith) (by linarith) (by linarith) (by norm_num) (by linarith) outer_weight)
  exact ⟨by simpa only [neg_sub,momentN] using ht,
    test_le (y:=y) (a:=L-y) (b:=U-y) (p:=fun x => max x 0) (by fun_prop)
      h (by ring) (by ring) (positive_test hy (by linarith) (by linarith) hd)⟩
#print axioms interior_moments
#print axioms exterior_moments
end AppendixD.Bayes
