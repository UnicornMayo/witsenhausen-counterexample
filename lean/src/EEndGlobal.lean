import EEndContinuation

/-! The signs of the two nominal heat coefficients hold for every
retained mean in either orientation. A direct reflection proof gives
a uniform bound on the predictor on its own reference group. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes AppendixD.Switch
set_option maxHeartbeats 1800000

theorem width_mono {x y : ℝ} (h : |x| ≤ y) : width x ≤ width y := by
  rcases h.eq_or_lt with h|h
  · subst y
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx,width,width,neg_neg,add_comm]
  have hy : 0 < y := (abs_nonneg _).trans_lt h
  let a := (y+x)/(2*y)
  let b := (y-x)/(2*y)
  have ha : 0 < a := div_pos (by linarith [(abs_lt.mp h).1]) (by positivity)
  have hb : 0 < b := div_pos (by linarith [(abs_lt.mp h).2]) (by positivity)
  have he : a+b = 1 := by unfold a b; field_simp;ring
  have ht : a*y+b*(-y) = x := by unfold a b;field_simp;ring
  have hu : a*(-y)+b*y = -x := by linarith only [ht]
  have h₁ := AppendixE.Ref.Rweak y (-y) ha hb he
  have h₂ := AppendixE.Ref.Rweak (-y) y ha hb he
  rw [ht] at h₁
  rw [hu] at h₂
  unfold width
  simp_rw [radius_eq]
  linarith only [h₁,h₂,congrArg (fun a => a*(AppendixE.Ref.R y+AppendixE.Ref.R (-y))) he]

theorem width26 : width 26 ≤ 7.70 := by
  have h₁ : R 26 ≤ 4.09 := by
    unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  have h₂ : R (-26) ≤ 3.60 := by
    unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  unfold width
  linarith

theorem narrow : width 7.30 ≤ 7 := by
  have h₁ : R 7.30 ≤ 3.50 := by
    unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  have h₂ : R (-7.30) ≤ 3.50 := by
    unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  unfold width
  linarith

theorem center_left {z : ℝ} (hq : 0 ≤ right z) : |z| ≤ N z := by
  suffices -z ≤ N z by rw [abs_le];constructor <;> linarith [gap_lower z]
  apply left_strict.le_iff_le.mp
  rw [step,show left (-z) = -right z by unfold left right;rw [neg_neg];ring]
  linarith

theorem center_mass_le {z : ℝ} (hq : 0 ≤ right z) :
    L z ≤ right z*width z/25 := by
  have hb := width_mono (center_left hq)
  have hw : 0 ≤ width z := by linarith [width_bound z]
  have he := comparison hq hw
  rw [show right z-width z = left z by linarith [length z],←m_integral] at he
  have hm : (∫ x in right z..right z+width z, γ x) ≤ M (N z) := by
    rw [m_integral,step]
    apply intervalIntegral.integral_mono_interval le_rfl (by linarith)
    · have hx := length (N z)
      rw [step] at hx
      linarith
    · exact .of_forall fun x => (γ_pos x).le
    exact γ_cont.intervalIntegrable _ _
  rw [L,log_le_iff_le_exp (div_pos (m_pos _) (m_pos _)),div_le_iff₀ (m_pos _)]
  exact he.trans (mul_le_mul_of_nonneg_left hm (exp_pos _).le)

theorem center_mass_ge {z : ℝ} (hq : 0 ≤ right z) (hu : z ≤ 7.30) :
    -3 ≤ L z := by
  let q := right z
  have hq' : 0 ≤ q := hq
  have hq₂ : γ q ≤ M z := by
    rw [m_integral]
    calc
      _ = (∫ _ in q-2..q, γ q/2) := by rw [intervalIntegral.integral_const,smul_eq_mul];ring
      _ ≤ (∫ x in q-2..q, γ x) := by
        apply intervalIntegral.integral_mono_on (by linarith)
          (continuous_const.intervalIntegrable _ _) (γ_cont.intervalIntegrable _ _)
        intro x hx
        have hw : -(drift q (x-q)) ≥ -0.08 := by
          have h₁ : (x-q)^2 ≤ 4 := by nlinarith [hx.1,hx.2]
          unfold drift
          linarith only [h₁,mul_nonpos_of_nonneg_of_nonpos hq' (sub_nonpos.mpr hx.2)]
        have hs := γ_shift q (x-q)
        rw [show q+(x-q) = x by ring] at hs
        rw [hs,div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-drift q (x-q))]) (γ_pos _).le
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_interval _ (by linarith) le_rfl
          (.of_forall fun x => (γ_pos x).le) (γ_cont.intervalIntegrable _ _)
        unfold q
        linarith [width_bound z,length z]
  have hm : M (N z) ≤ 10 * γ q := by
    have ht : |N z| ≤ 26 := by
      have hh := center_left hq
      rw [abs_of_nonneg ((abs_nonneg _).trans hh)]
      have hu' : N 7.30 ≤ 26 := by linarith [below (z:=7.30) le_rfl (by norm_num)]
      exact (mono_N.monotone hu).trans hu'
    rw [m_integral,step]
    have hv : q ≤ right (N z) := by have hh := (ordered (N z)).le;rw [step] at hh;exact hh
    apply le_trans (b:= ∫ _ in q..right (N z), γ q)
    · apply intervalIntegral.integral_mono_on hv (γ_cont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro x hx
      have hs := γ_shift q (x-q)
      rw [show q+(x-q) = x by ring] at hs
      rw [hs]
      apply mul_le_of_le_one_right (γ_pos _).le
      rw [exp_le_one_iff]
      unfold drift
      linarith only [mul_nonneg hq' (sub_nonneg.mpr hx.1),sq_nonneg (x-q)]
    rw [intervalIntegral.integral_const,smul_eq_mul]
    have hw := length (N z)
    rw [step] at hw
    exact mul_le_mul_of_nonneg_right (by unfold q; linarith [width_mono ht,width26]) (γ_pos _).le
  have he : 10 ≤ exp 3 := by
    rw [show (3:ℝ)=(↑(3:ℕ):ℝ)*1 by norm_num, exp_nat_mul]
    exact le_trans (b:=(2.7:ℝ)^3) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  rw [L,le_log_iff_exp_le (div_pos (m_pos _) (m_pos _)),exp_neg,inv_eq_one_div,
    div_le_div_iff₀ (exp_pos _) (m_pos _)]
  linarith only [hm,mul_le_mul hq₂ he (by norm_num) (m_pos _).le]

theorem center_logs {z : ℝ} (hq : 0 ≤ right z) (hu : z ≤ 7.30) :
    |L z| ≤ (N z-z)*((N z-z)/2-2.65) := by
  have ht : |z| ≤ 7.30 := by
    have hf : R (-7.30) ≤ 3.50 := by
      unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
    rw [abs_le]
    refine ⟨?_,hu⟩
    by_contra! hh
    have hg := right_strict hh
    unfold right at *
    linarith
  have hw := (width_mono ht).trans narrow
  have hh : right z ≤ 11 := by
    have hf : R 7.30 ≤ 3.50 := by
      unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
    exact (right_strict.monotone hu).trans (by unfold right;linarith)
  have hd := gap_lower z
  have hp : 3.5 ≤ (N z-z)*((N z-z)/2-2.65) := by
    nlinarith only [hd,sq_nonneg (N z-z-6.488)]
  exact le_trans (b:=3.5) (abs_le.mpr
    ⟨by linarith [center_mass_ge hq hu],(center_mass_le hq).trans (by
      linarith only [mul_le_mul hh hw (by linarith [width_bound z]) (by norm_num)])⟩) hp

theorem coeff_pos_right {z : ℝ} (hq : 0 ≤ right z) (hu : z ≤ 45) :
    (0 ≤ alpha z ∧ 0 ≤ beta z) ∧ (0 ≤ alpha (-N z) ∧ 0 ≤ beta (-N z)) := by
  rcases le_total 7.30 z with hl|hl
  · exact coeff_signs hl hu
  have hd : 6.48 ≤ N z-z := by linarith [gap_lower z]
  have hw : N z-z ≤ 10 := by
    have hz : -55 ≤ z := by
      by_contra! hs
      have hh := right_strict hs
      unfold right at hq hh
      linarith [upper (-55) le_rfl (by norm_num)]
    rw [gap]
    have hn := center_left hq
    linarith [upper z hz hu,upper (-N z) (neg_le_neg (top₃ hu))
      (by linarith [abs_nonneg z])]
  refine ⟨Heat.nonnegative hd hw (center_logs hq hl),?_⟩
  unfold alpha beta
  rw [reflected,flip_log,show -z - -N z = N z-z by ring]
  exact Heat.nonnegative hd hw (by rw [abs_neg];exact center_logs hq hl)

theorem nominal_signs {z : ℝ} (hz : |z| ≤ 26) : 0 ≤ alpha z ∧ 0 ≤ beta z := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  rcases le_total 0 (right z) with h|h
  · exact (coeff_pos_right h (by linarith)).1
  have hp : 0 ≤ right (-N z) := by
    have he := step z
    unfold right left at *
    linarith
  have hr := (coeff_pos_right hp (by linarith [gap_lower z])).2
  rwa [reflected,neg_neg] at hr

theorem stiffness_lower {z : ℝ} (hz : |z| ≤ 26) : 1.04 ≤ stiffness z := by
  unfold stiffness
  linarith [(nominal_signs hz).1,(nominal_signs (z:=-z) (by rwa [abs_neg])).1]

#print axioms nominal_signs
#print axioms stiffness_lower

/-- Compare [m−0.5,m] with [m,m+1.5] by dilation about m. -/
theorem short_mean {m : ℝ} (hm : m ≤ 23.5) :
    0 ≤ ∫ x in m-0.5..m+1.5, (x-m)*γ x := by
  let F (x : ℝ) := (x-m)*γ x
  have hc : Continuous F := (continuous_id'.sub continuous_const).mul γ_cont
  have h₁ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 0.5) : γ (m-x) ≤ 9*γ (3*x+m) := by
    have hs : (3*x+m)^2-(m-x)^2 ≤ 100 := by
      nlinarith only [mul_le_mul hm hx.2 hx.1 (by norm_num),pow_le_pow_left₀ hx.1 hx.2 2]
    have ht : exp 2 ≤ 9 := by
      rw [show (2:ℝ)=(↑(2:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 2).trans
        (by norm_num)
    refine le_trans (b:= exp 2*γ (3*x+m)) ?_ (mul_le_mul_of_nonneg_right ht (γ_pos _).le)
    unfold γ NormalTail.φ
    rw [←mul_div_assoc,mul_left_comm (exp 2),←exp_add]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by unfold NormalTail.c;positivity)
    rw [exp_le_exp]
    linarith only [hs]
  have h₂ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 0.5) : -F (m-x) ≤ 3*F (3*x+m) := by
    unfold F
    linarith only [mul_le_mul_of_nonneg_left (h₁ x hx) hx.1]
  have hi := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ) ≤ 0.5)
    ((show Continuous (fun x => -F (m-x)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => 3*F (3*x+m)) by fun_prop).intervalIntegrable _ _) h₂
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left,sub_zero,
    ←smul_eq_mul,intervalIntegral.smul_integral_comp_mul_add,
    mul_zero,zero_add,show (3:ℝ)*0.5+m=m+1.5 by ring] at hi
  change 0 ≤ ∫ x in m-0.5..m+1.5, F x
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ m)
    (hc.intervalIntegrable _ _)]
  linarith

theorem mean_floor {z : ℝ} (hz : z ≤ 26) : left z+0.5 ≤ b z := by
  let m := left z+0.5
  have hm : m ≤ 23.5 := by unfold m left;linarith [floor (-z)]
  have he : 0 ≤ ∫ x, x-m ∂group z := by
    unfold group
    rw [source_set measurableSet_Ioc,←intervalIntegral.integral_of_le (ordered z).le]
    simp_rw [mul_comm (γ _) (_-m)]
    have hc : Continuous (fun x => (x-m)*γ x) := (continuous_id'.sub continuous_const).mul γ_cont
    have hs : m+1.5 ≤ right z := by unfold m;linarith [length z,width_bound z]
    have hi := short_mean hm
    rw [show m-0.5 = left z by unfold m;ring] at hi
    rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (m+1.5))
      (hc.intervalIntegrable _ _)]
    exact add_nonneg hi (intervalIntegral.integral_nonneg hs
      (fun x hx => mul_nonneg (by linarith [hx.1]) (γ_pos x).le))
  rw [integral_sub (int_group z continuous_id') (integrable_const _),integral_const,
    smul_eq_mul] at he
  rw [b,le_div_iff₀ (m_pos _),mul_comm _ (M z)]
  exact sub_nonneg.mp he

theorem on_group {z x : ℝ} (hz : |z| ≤ 26) (hx : x ∈ Icc (left z) (right z)) :
    |v z x| ≤ 0.278 := by
  have hd := stiffness_lower hz
  have hp : 0 < stiffness z := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hb : b z ≤ right z-0.5 := by
    have hh := mean_floor (by linarith : -z ≤ 26)
    rw [neg_b,show left (-z) = -right z by unfold left right;rw [neg_neg];ring] at hh
    linarith
  have hw := (width_mono hz).trans width26
  have hs : |x-b z| ≤ 7.20 := by
    exact abs_le.mpr ⟨by linarith [length z,hx.1],by linarith [length z,hx.2,mean_floor hu]⟩
  rw [v,k,abs_mul,abs_of_pos (show 0 < 0.04/stiffness z by positivity),div_mul_eq_mul_div,
    div_le_iff₀ hp]
  linarith only [hd,hs]

#print axioms on_group
end AppendixE.End.Ref

namespace AppendixE.End.Ref
open MeasureTheory Real Set Filter Topology AppendixA
set_option maxHeartbeats 1300000

theorem A_nonneg (z : ℝ) : 0 ≤ A z := by
  let d := N z-z
  have hd : 0 < d := by unfold d;linarith [gap_lower z]
  apply mul_nonneg hd.le
  apply ge_of_tendsto (intervalIntegral_tendsto_integral (int_A z)
    (show Tendsto (fun x : ℝ => -x) atTop atBot from tendsto_neg_atTop_atBot) tendsto_id)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [id_eq]
  apply le_trans _ (intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (by linarith : -t ≤ t)
    (fun y _ => (Heat.dw d (L z) y).continuousAt.continuousWithinAt)
    (fun y _ => (Heat.dw d (L z) y).hasDerivWithinAt) (int_A z).integrableOn ?_)
  · apply sub_nonneg.mpr
    unfold Heat.w Heat.ratio
    rw [show phi (-t)=phi t by unfold phi;rw [neg_sq]]
    apply div_le_div_of_nonneg_left (phi_pos _).le (by positivity)
    exact add_le_add le_rfl (exp_le_exp.mpr (by nlinarith only [mul_nonneg ht hd.le]))
  intro y _
  apply mul_le_mul_of_nonneg_right _ (Heat.wpos _ _ _).le
  apply sub_le_sub _ le_rfl
  have hp : 0 < Heat.ratio d (L z) y := exp_pos _
  rw [div_le_iff₀ (by positivity : 0 < 1+Heat.ratio d (L z) y)]
  change d*Heat.ratio d (L z) y ≤ d*(1+Heat.ratio d (L z) y)
  linarith

#print axioms A_nonneg
end AppendixE.End.Ref
