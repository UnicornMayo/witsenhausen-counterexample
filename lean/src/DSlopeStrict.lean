import DSlopeGaussian

/-! Strictness for a nonzero tilt. The part of the interval not paired
by reflection about its mean contributes a strictly signed third moment. -/
noncomputable section
namespace AppendixD.Trunc
open Real Set MeasureTheory
open scoped NNReal
set_option maxHeartbeats 2100000

variable {p b t : ℝ}

theorem mean_pos (hb : 0 < b) (ht : 0 < t) (p : ℝ) : 0 < mean p b t := by
  apply div_pos _ (mass hb p t)
  rw [M_interval hb,show -b = 2*0-b by ring,mirror (raw_cont _ _ _)]
  apply intervalIntegral.integral_pos hb
  · unfold raw w; fun_prop
  · intro x hx
    have h : w p t (-x) ≤ w p t x :=
      exp_le_exp.mpr (by nlinarith only [mul_nonneg ht.le hx.1.le])
    simp only [raw,pow_one,mul_zero,zero_sub]
    linarith only [mul_le_mul_of_nonneg_left h hx.1.le]
  · refine ⟨b,right_mem_Icc.mpr hb.le,?_⟩
    have h : w p t (-b) < w p t b := exp_lt_exp.mpr (by nlinarith only [mul_pos ht hb])
    simp only [raw,pow_one,mul_zero,zero_sub]
    linarith only [mul_lt_mul_of_pos_left h hb]

theorem skew_aux_strict (hb : 0 < b) (ht : 0 < t) (p : ℝ) :
    0 < ∫ x in -b..b, ((b-mean p b t)^2-(x-mean p b t)^2)*(x-mean p b t)*w p t x := by
  let m := mean p b t
  let f := fun x => ((b-m)^2-(x-m)^2)*(x-m)*w p t x
  have hc : Continuous f := by unfold f w; fun_prop
  obtain ⟨_,hu,he⟩ := mean_bounds hb ht.le p
  have hm : 0 < m := mean_pos hb ht p
  change m ≤ b at hu
  change p*m ≤ t at he
  change 0 < ∫ x in -b..b, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-b) (2*m-b)) (hc.intervalIntegrable _ b),mirror hc]
  apply add_pos_of_pos_of_nonneg
  · refine intervalIntegral.integral_pos (by linarith) hc.continuousOn ?_ ?_
    · intro x hx
      have hl : (b-m)^2 ≤ (x-m)^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ m-x-(b-m) by linarith [hx.2])
          (show 0 ≤ m-x+(b-m) by linarith [hx.2])]
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl)
        (by linarith [hx.2])) (pos _ _ _).le
    · refine ⟨-b,left_mem_Icc.mpr (by linarith),?_⟩
      have hneg : (b-m)^2-(-b-m)^2 < 0 := by nlinarith only [mul_pos hb hm]
      exact mul_pos (mul_pos_of_neg_of_neg hneg (by linarith)) (pos _ _ _)
  · apply intervalIntegral.integral_nonneg hu
    intro x hx
    have h1 : w p t (2*m-x) ≤ w p t x :=
      exp_le_exp.mpr (by linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr he)])
    have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (sub_le_sub_right hx.2 m) 2
    have h3 := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hx.1)
    unfold f
    linarith only [mul_le_mul_of_nonneg_left h1 h3]

theorem skew_strict (hb : 0 < b) (ht : 0 < t) (p : ℝ) :
    M p b t 3-3*mean p b t*M p b t 2+2*mean p b t^3*M p b t 0 < 0 := by
  let m := mean p b t
  let A := (b-m)^2-3*m^2
  let B := m^3-(b-m)^2*m
  have h := skew_aux_strict hb ht p
  have hid : (fun x => ((b-mean p b t)^2-(x-mean p b t)^2)*(x-mean p b t)*w p t x) =
      fun x => (3*m*raw p t 2 x-raw p t 3 x)+(A*raw p t 1 x+B*raw p t 0 x) := by
    ext x; unfold raw A B m; ring
  have h1 : IntegrableOn (fun x => 3*m*raw p t 2 x-raw p t 3 x) (Icc (-b) b) :=
    ((raw_int _ _ _ _).const_mul _).sub (raw_int _ _ _ _)
  have h2 : IntegrableOn (fun x => A*raw p t 1 x+B*raw p t 0 x) (Icc (-b) b) :=
    ((raw_int _ _ _ _).const_mul _).add ((raw_int _ _ _ _).const_mul _)
  rw [hid,intervalIntegral.integral_of_le (by linarith : -b ≤ b),← integral_Icc_eq_integral_Ioc,
    integral_add h1 h2,integral_sub ((raw_int _ _ _ _).const_mul _) (raw_int _ _ _ _),
    integral_add ((raw_int _ _ _ _).const_mul _) ((raw_int _ _ _ _).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at h
  change 0 < 3*m*M p b t 2-M p b t 3+(A*M p b t 1+B*M p b t 0) at h
  rw [centered hb p t] at h
  unfold A B m at h
  linarith only [h]

theorem strictly_decreasing (hb : 0 < b) (p : ℝ) : StrictAntiOn (V p b) (Ici 0) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (fun x _ => (deriv_V hb p x).continuousAt.continuousWithinAt)
    (fun x _ => (deriv_V hb p x).hasDerivWithinAt)
  intro x hx
  rw [interior_Ici] at hx
  exact div_neg_of_neg_of_pos (skew_strict hb (mem_Ioi.mp hx) p) (mass hb p x)

theorem tilted_tail_strict {v : ℝ≥0} (hv : 0 < v) (hb : 0 < b) :
    StrictAntiOn (conditionalVar v b) (Ici 0) ∧
    conditionalVar v b 0 ≤ b^2/(3+2*b^2/(5*v)) := by
  refine ⟨?_,(tilted_tail hv hb).2⟩
  have h : 0 < (v:ℝ) := by exact_mod_cast hv
  intro x hx y hy hxy
  rw [conditional_formula hv hb,conditional_formula hv hb]
  exact strictly_decreasing hb _ (mem_Ici.mpr (div_nonneg hx h.le))
    (mem_Ici.mpr (div_nonneg hy h.le)) (div_lt_div_of_pos_right hxy h)

#print axioms tilted_tail_strict
end AppendixD.Trunc
