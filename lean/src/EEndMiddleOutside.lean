import EEndMiddleMotion

/-! Beyond the short central switch interval, the exterior credit
can be compared at the fixed endpoint of that interval. -/
noncomputable section
namespace AppendixE.End.Ref.Mid
open MeasureTheory Real Set AppendixD.Bayes
set_option maxHeartbeats 2600000
variable {z x : ℝ}

theorem ray_increase (hl : 7.30 ≤ z) (hx : stop z ≤ x) (t : ℝ) :
    ray z (stop z) t ≤ ray z x t := by
  have hs : 0 ≤ slope z := by unfold slope;linarith
  have ht : h z (stop z) ≤ h z x := by
    unfold h
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hx le_rfl) hs)
  unfold ray
  exact min_le_min (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_max_right _ _) (max_le_max (sub_le_sub ht le_rfl) le_rfl) 2) (by norm_num))) le_rfl

theorem ray_small (hu : z < 17) {t : ℝ} (ht : stop z ≤ t) : ray z (stop z) t ≤ 0.544 := by
  have hh : h z (stop z)-t ≤ 3.05 := by
    unfold h slope stop at *
    linarith
  unfold ray
  apply le_trans (min_le_left _ _)
  linarith only [pow_le_pow_left₀ (le_max_right _ _) (max_le hh (by norm_num)) 2]

theorem compare_tail (hl : 7.30 ≤ z) (hu : z < 17) (hx : stop z ≤ x) :
    I z (stop z)-0.544*(G x-G (stop z)) ≤ Price.exterior z x := by
  have hw : Window z (stop z) := ⟨hl,hu,by unfold stop;linarith,le_rfl⟩
  have hd : Disjoint (Ioc (stop z) x) (Ioi x) :=
    disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  have hs := setIntegral_union hd measurableSet_Ioi
    (int_ray z (stop z)).integrableOn (int_ray z (stop z)).integrableOn
  have ht := setIntegral_union hd measurableSet_Ioi
    (integrable_const (μ:=source) (1:ℝ)).integrableOn (integrable_const _).integrableOn
  rw [Ioc_union_Ioi_eq_Ioi hx] at hs ht
  simp only [setIntegral_const,smul_eq_mul,mul_one] at ht
  change tail (stop z)=source.real (Ioc (stop z) x)+tail x at ht
  have h₁ : (∫ t in Ioc (stop z) x, ray z (stop z) t ∂source) ≤
      source.real (Ioc (stop z) x)*0.544 := by
    rw [←smul_eq_mul,←setIntegral_const]
    exact setIntegral_mono_on (int_ray _ _).integrableOn (integrable_const _).integrableOn
      measurableSet_Ioc (fun t ht => ray_small hu ht.1.le)
  have h₂ := setIntegral_mono (s:=Ioi x) (int_ray z (stop z)).integrableOn
    (int_ray z x).integrableOn (ray_increase hl hx)
  rw [←ray_integral hw,ext hu]
  have h₃ : 0 ≤ source.real (Ioc (stop z) x) := measureReal_nonneg
  linarith only [h₁,h₂,h₃,hs,ht,tail_compl x,tail_compl (stop z)]

theorem beyond (hl : 7.30 ≤ z) (hu : z < 17) (hx : stop z ≤ x) (hx' : x ≤ z+4.81)
    (ha : alpha z ≤ 0.022) (hv : u z ≤ 0.004) :
    0.544 ≤ slopeJ z (fun _ => 0) x := by
  have h₁ : z+2.16 ≤ x := by unfold stop at hx;linarith
  obtain ⟨_,_,_,h₂⟩ := predictor hl hu h₁
  have h₃ := (Pbounds hl hu h₁ ha hv (r:=0.260) (by norm_num) (by linarith)).1
  have hh : 0 ≤ x-z-4.2 := by unfold stop at hx;linarith
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ x-z+0.14*z)
    (show x-z+0.14*z ≤ 7.19 by linarith) 2
  unfold slopeJ right
  unfold err at h₃
  linarith only [h₂,h₃,A_nonneg (-z),hs,hh,sq_nonneg (x-z-4.2),(radius hl hu).1]

theorem after_stop (hl : 7.30 ≤ z) (hu : z < 17) (hx : stop z ≤ x) (hx' : x ≤ z+4.81)
    (ha : alpha z ≤ 0.022) (hv : u z ≤ 0.004) (ε : ℝ) :
    terminal z ε (I z) (stop z) ≤ terminal z ε (Price.exterior z) x := by
  let J (t : ℝ) := terminal z ε (fun _ => 0) t-0.544*G t
  have hd (t : ℝ) : HasDerivAt J ((slopeJ z (fun _ => 0) t-0.544)*γ t) t := by
    have h₁ := terminal_deriv (I:=fun _ => 0) (i:=fun _ => 0) z ε
      (show HasDerivAt (fun _ => (0:ℝ)) (0*γ t) t by simpa using hasDerivAt_const t (0:ℝ))
    exact (h₁.sub ((stateLaw.derivative t).const_mul 0.544)).congr_deriv (by ring)
  have hm : MonotoneOn J (Icc (stop z) x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    have hs : t ∈ Icc (stop z) x := interior_subset ht
    rw [(hd t).deriv]
    exact mul_nonneg (sub_nonneg.mpr (beyond hl hu hs.1 (hs.2.trans hx') ha hv))
      (AppendixD.Force.gamma_pos _).le
  have hs := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  unfold J terminal at *
  linarith only [hs,compare_tail hl hu hx]

#print axioms after_stop
end AppendixE.End.Ref.Mid
