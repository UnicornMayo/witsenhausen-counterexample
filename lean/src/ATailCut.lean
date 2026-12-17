import ABand
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

/-! An independent check of the explicit two-sided tail estimate in Appendix A.
The integrand here is the whole charge, including the unweighted part. -/
noncomputable section
namespace AppendixA.TailCut
open MeasureTheory Real Set Exponential
set_option maxHeartbeats 1500000

theorem lower_sqrt : (4.242 : ℝ) < √18 := (lt_sqrt (by norm_num)).mpr (by norm_num)
theorem upper_sqrt : √18 < (4.243 : ℝ) := (sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem delta_right {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : √18 ≤ y) :
    t^2*(√18-t/2)^2/2 ≤ Δ (t*y-t^2/2) := by
  have hp : 0 < √18-t/2 := by linarith [lower_sqrt]
  have hv : t*(√18-t/2) ≤ t*y-t^2/2 := by linarith [mul_le_mul_of_nonneg_left hy ht.le]
  have h := (mul_pos ht hp).le
  unfold Δ
  linarith only [exp_three (t*y-t^2/2),pow_nonneg (h.trans hv) 3,
    pow_le_pow_left₀ h hv 2]

theorem delta_neg_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Δ (-a) ≤ Δ (-b) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) (exp_pos (-a)).le
  rw [← exp_add,show -a+(a-b) = -b by ring] at h
  have e := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  unfold Δ
  linarith only [h,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr hab)]

theorem delta_left {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : y ≤ -√18) :
    9*t^2/(1+1.5*t+0.84*t^2) ≤ Δ (t*y-t^2/2) := by
  let a := t*(√18+t/2)
  have h : 0 ≤ a := by unfold a; positivity
  have ha : a ≤ -(t*y-t^2/2) := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_left hy ht.le]
  have hm := delta_neg_mono h ha
  rw [neg_neg] at hm
  refine le_trans ?_ hm
  rw [div_le_iff₀ (by positivity)]
  have hsq : 18*t^2 ≤ a^2 := by
    unfold a
    rw [mul_pow,mul_comm (18:ℝ)]
    have hb := pow_le_pow_left₀ (sqrt_nonneg (18:ℝ))
      (show √18 ≤ √18+t/2 by linarith) 2
    rw [sq_sqrt (by norm_num)] at hb
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hu' : a ≤ t*(4.243+0.23) :=
    mul_le_mul_of_nonneg_left (by linarith [upper_sqrt]) ht.le
  have hu'' : a ≤ 4.243*t+t^2/2 := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_left upper_sqrt.le ht.le]
  have hp : 1-(-a)/3+(-a)^2/30 ≤ 1+1.5*t+0.84*t^2 := by
    linarith only [hu'',pow_le_pow_left₀ h hu' 2,ht,sq_nonneg t]
  have hd : 0 ≤ Δ (-a) := by unfold Δ; linarith only [add_one_le_exp (-a)]
  linarith only [hsq,lower (-a),mul_le_mul_of_nonneg_left hp hd]

theorem delta_tail {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : √18 ≤ |y|) :
    1.45*(6.2-16*t)*t^2 ≤ Δ (t*y-t^2/2) := by
  rcases le_abs'.mp hy with h|h
  · refine le_trans ?_ (delta_left ht hu h)
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg t,pow_nonneg ht.le 3,pow_nonneg ht.le 4,pow_nonneg ht.le 5]
  refine le_trans ?_ (delta_right ht hu h)
  have hp : 1.45*(6.2-16*t) ≤ (√18-t/2)^2/2 := by
    linarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 18),
      mul_le_mul_of_nonneg_right upper_sqrt.le ht.le,ht,sq_nonneg t]
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg t)]

theorem entropy (v : ℝ) :
    (exp v-1)^2 ≤ 2*max 1 (exp v)*Δ v := by
  unfold Δ
  rcases le_total 0 v with h|h
  · rw [max_eq_right (one_le_exp_iff.mpr h)]
    have hs := mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr h) (exp_pos v).le
    rw [sinh_eq] at hs
    have hej : exp v * exp (-v) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    linarith only [hs,hej]
  rw [max_eq_left (exp_le_one_iff.mpr h)]
  let f : ℝ → ℝ := fun x => 2*(exp x-1-x)-(exp x-1)^2
  have df (x : ℝ) : HasDerivAt f (-2*(exp x-1)^2) x := by
    have d := (hasDerivAt_exp x).sub_const 1
    exact ((((d.sub (hasDerivAt_id' x)).const_mul 2).sub (d.pow 2))).congr_deriv
      (by norm_num; ring)
  have hm : Antitone f := antitone_of_deriv_nonpos (fun x => (df x).differentiableAt)
    (fun x => by rw [(df x).deriv]; nlinarith [sq_nonneg (exp x-1)])
  have h0 : f 0 = 0 := by simp [f]
  have h1 := hm h
  rw [h0] at h1
  unfold f at h1
  linarith only [h1]

theorem denominator {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : √18 ≤ |y|) :
    (1-1/1.45) * Δ (t*y-t^2/2) ≤ denom mask (coeff t) t y := by
  have hmask : mask y ≤ 1 :=
    div_le_self (by norm_num) (by linarith [exp_pos (5-y^2)])
  have hb := mul_le_of_le_one_right (coeff_pos t ht hu).le hmask
  have hd := delta_tail ht hu hy
  unfold denom
  unfold Δ at hd ⊢
  norm_num at hd ⊢
  unfold coeff at hb ⊢
  linarith only [hb,hd]

theorem denominator_pos {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : √18 ≤ |y|) :
    0 < denom mask (coeff t) t y := by
  refine lt_of_lt_of_le (mul_pos (by norm_num) ?_) (denominator ht hu hy)
  rcases le_abs'.mp hy with h|h
  · exact lt_of_lt_of_le (by positivity) (delta_left ht hu h)
  have hp : 0 < √18-t/2 := by linarith [lower_sqrt]
  exact lt_of_lt_of_le (by positivity) (delta_right ht hu h)

theorem charge_tail {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : √18 ≤ |y|) :
    (U t y)^2 / denom mask (coeff t) t y ≤ 6.45 * max 1 (exp (t*y-t^2/2)) := by
  have hd := denominator ht hu hy
  have hp := denominator_pos ht hu hy
  have h : 2*Δ (t*y-t^2/2) ≤ 6.45 * denom mask (coeff t) t y := by
    norm_num at hd
    linarith only [hd,hp]
  rw [div_le_iff₀ hp,U]
  linarith only [entropy (t*y-t^2/2),
    mul_le_mul_of_nonneg_right h (show 0 ≤ max 1 (exp (t*y-t^2/2)) by positivity)]

theorem charge_right {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : √18 ≤ y) :
    charge (coeff t) t y ≤ 6.45 * phi (y-t) := by
  have hv : 0 ≤ t*y-t^2/2 := by
    linarith only [mul_le_mul_of_nonneg_left (show t/2 ≤ y by linarith [lower_sqrt]) ht.le]
  have h := charge_tail ht hu (hy.trans (le_abs_self y))
  rw [max_eq_right (one_le_exp_iff.mpr hv)] at h
  rw [charge,shift_density,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (phi_pos y).le

theorem charge_left {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : y ≤ -√18) :
    charge (coeff t) t y ≤ 6.45 * phi y := by
  have hv : t*y-t^2/2 ≤ 0 := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le (show y ≤ 0 by linarith [lower_sqrt]),
      sq_nonneg t]
  have h := charge_tail ht hu (le_abs'.mpr (.inl hy))
  rw [max_eq_left (exp_le_one_iff.mpr hv),mul_one] at h
  exact mul_le_mul_of_nonneg_right h (phi_pos y).le

/-- Mills' upper bound by an exponential tangent at the endpoint. -/
theorem mills {r s : ℝ} (h : 0 < r-s) :
    (∫ y in Ioi r, phi (y-s)) ≤ phi (r-s) / (r-s) := by
  let a := r-s
  let c := exp (a^2/2+a*s)/√(2*π)
  have ht : -a < 0 := neg_neg_of_pos h
  have hi : IntegrableOn (fun y => c * exp (-a*y)) (Ioi r) volume :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi ht r) c
  have hb (y : ℝ) : phi (y-s) ≤ c * exp (-a*y) := by
    unfold phi c
    rw [div_mul_eq_mul_div,← exp_add]
    exact div_le_div_of_nonneg_right (exp_monotone (by linarith [sq_nonneg (y-s-a)]))
      (sqrt_nonneg _)
  refine (setIntegral_mono ((Tail.int_phi.comp_sub_right s).integrableOn) hi hb).trans_eq ?_
  rw [integral_const_mul,integral_exp_mul_Ioi ht r,neg_div_neg_eq]
  unfold c a phi
  rw [← mul_div_assoc,div_mul_eq_mul_div,← exp_add]
  rw [show (r-s)^2/2+(r-s)*s+ -(r-s)*r = -(r-s)^2/2 by ring]

theorem endpoint {q x k : ℝ} (hq : 0 < q) (hx : q ≤ x) (hk : 0 < k)
    (h : k ≤ exp (x^2/2)) : phi x / x ≤ 1/(2.505*q*k) := by
  have hp : 2.505 < √(2*π) := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
  rw [phi,neg_div,exp_neg,← one_div,div_div,div_div]
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  have h1 := mul_le_mul (mul_le_mul hp.le hx hq.le (sqrt_nonneg _)) h hk.le
    (mul_nonneg (sqrt_nonneg _) (hq.le.trans hx))
  linarith only [h1]

theorem numerical {t : ℝ} (hu : t ≤ 0.46) :
    6.45 * (phi (√18) / √18) + 6.45 * (phi (√18-t) / (√18-t)) < 0.00061 := by
  have he : (2.7182:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h9 : (2.7182:ℝ)^9 ≤ exp ((√18)^2/2) := by
    rw [sq_sqrt (by norm_num),show (18:ℝ)/2 = (↑(9:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he _
  have hq : 3.782 ≤ √18-t := by linarith [lower_sqrt]
  have h7 : (2.7182:ℝ)^7*1.16125 ≤ exp ((√18-t)^2/2) := by
    have h : 1.16125 ≤ exp 0.15 := by linarith only [exp_three 0.15]
    have hr := mul_le_mul (pow_le_pow_left₀ (by norm_num) he 7) h (by norm_num) (by positivity)
    rw [← exp_nat_mul,← exp_add] at hr
    refine hr.trans (exp_monotone ?_)
    norm_num
    linarith only [pow_le_pow_left₀ (by norm_num) hq 2]
  have h1 := endpoint (by norm_num) lower_sqrt.le (by norm_num) h9
  have h2 := endpoint (by norm_num) hq (by norm_num) h7
  norm_num at h1 h2
  linarith only [h1,h2]

theorem integrableOn_tail {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46)
    {S : Set ℝ} (hs : MeasurableSet S) (hs' : ∀ y ∈ S, √18 ≤ |y|)
    {f : ℝ → ℝ} (hf : Integrable f volume) (h : ∀ y ∈ S, charge (coeff t) t y ≤ f y) :
    IntegrableOn (charge (coeff t) t) S volume := by
  apply (hf.integrableOn (s:=S)).mono_nonneg
  · apply Measurable.aestronglyMeasurable
    unfold charge U denom mask phi
    fun_prop
  · refine (ae_restrict_mem hs).mono fun y hy => ?_
    have := denominator_pos ht hu (hs' y hy)
    have := phi_pos y
    change 0 ≤ charge (coeff t) t y
    unfold charge
    positivity
  · exact (ae_restrict_mem hs).mono h

theorem tail_bound {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) :
    (∫ y in {y : ℝ | √18 ≤ |y|}, charge (coeff t) t y) < 0.00061 := by
  have hn := (Tail.int_phi.const_mul (6.45:ℝ))
  have hp := ((Tail.int_phi.comp_sub_right t).const_mul (6.45:ℝ))
  have hi := integrableOn_tail ht hu measurableSet_Iic
    (fun _ h => le_abs'.mpr (.inl h)) hn (fun _ h => charge_left ht hu h)
  have hj := integrableOn_tail ht hu measurableSet_Ici
    (fun _ h => le_abs'.mpr (.inr h)) hp (fun _ h => charge_right ht hu h)
  have he : {y : ℝ | √18 ≤ |y|} = Iic (-√18) ∪ Ici (√18) := by
    ext y
    exact le_abs' (a:=(√18:ℝ)) (b:=y)
  have hd : Disjoint (Iic (-√18)) (Ici (√18)) :=
    Set.disjoint_left.mpr fun _ ha hb => by
      have h := (mem_Ici.mp hb).trans (mem_Iic.mp ha)
      linarith [lower_sqrt]
  rw [he,setIntegral_union hd measurableSet_Ici hi hj]
  have h1 := setIntegral_mono_on hi hn.integrableOn measurableSet_Iic
    (fun _ h => charge_left ht hu h)
  have h2 := setIntegral_mono_on hj hp.integrableOn measurableSet_Ici
    (fun _ h => charge_right ht hu h)
  rw [integral_const_mul,← integral_comp_neg_Ioi _ phi] at h1
  rw [integral_const_mul,integral_Ici_eq_integral_Ioi (f:=fun y => phi (y-t))] at h2
  have hm := mills (r:=√18) (s:=0) (by linarith [lower_sqrt])
  simp only [sub_zero] at hm
  have hp' := mills (r:=√18) (s:=t) (by linarith [lower_sqrt])
  have hsym (x : ℝ) : phi (-x) = phi x := by simp [phi]
  simp only [hsym] at h1
  linarith only [h1,h2,hm,hp',numerical hu]

#print axioms tail_bound
end AppendixA.TailCut
