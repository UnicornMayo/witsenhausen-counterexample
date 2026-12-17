import EPenalty
import EShortCurve

noncomputable section
namespace AppendixE.Short
open AppendixD.Force Set Real Ref
set_option maxHeartbeats 1800000

private theorem weaken {a b t : ℝ} (h : a ≤ b) (he : b*exp (t^2/100) ≤ B t) :
    a*exp (t^2/100) ≤ B t := (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans he

theorem envelope {t : ℝ} (ht : t ∈ Icc 3.2 15.2) :
    ∃ k, 0 ≤ k ∧ k*exp (t^2/100) ≤ B t ∧ 15.231 + 15 * surv (t-7.6) < 68000*0.07978*k^2 := by
  rcases le_total t 13 with h|h
  · refine ⟨0.079,by norm_num,interpolate (x:=3.2) (y:=13) (by norm_num) (by norm_num) ⟨ht.1,h⟩
      (by norm_num) knot₀ knot₁,?_⟩
    linarith only [surv_le (t-7.6)]
  rcases le_total t 14.9 with h'|h'
  · refine ⟨0.0575,by norm_num,interpolate (x:=13) (y:=14.9) (by norm_num) (by norm_num) ⟨h,h'⟩
      (by norm_num) (weaken (b:=0.079) (by norm_num) knot₁) knot₂,?_⟩
    linarith only [(surv_anti (show 5.4 ≤ t-7.6 by linarith)).trans surv_1]
  rcases le_total t 15.15 with h''|h''
  · refine ⟨0.05515,by norm_num,interpolate (x:=14.9) (y:=15.15) (by norm_num) (by norm_num) ⟨h',h''⟩
      (by norm_num) (weaken (b:=0.0575) (by norm_num) knot₂) knot₃,?_⟩
    linarith only [(surv_anti (show 7.3 ≤ t-7.6 by linarith)).trans surv_2]
  refine ⟨0.05475,by norm_num,interpolate (x:=15.15) (y:=15.2) (by norm_num) (by norm_num) ⟨h'',ht.2⟩
    (by norm_num) (weaken (b:=0.05515) (by norm_num) knot₃) knot₄,?_⟩
  linarith only [(surv_anti (show 7.55 ≤ t-7.6 by linarith)).trans surv_3]

private theorem cancel (k t : ℝ) :
    γ t * (k*exp (t^2/100))^2 = γ 0*k^2 := by
  rw [gamma_ratio 0 t,mul_pow,sq (exp _),← exp_add]
  have h : exp ((0^2-t^2)/50)*exp (t^2/100+t^2/100) = 1 := by
    rw [← exp_add,show ((0:ℝ)^2-t^2)/50+(t^2/100+t^2/100)=0 by ring,exp_zero]
  linear_combination γ 0 * k^2 * h

theorem penalty {z d : ℝ} (hz : z ∈ Icc (-3.75) 12) (hd : d ∈ Icc 5.8 6.4) :
    allowance + 15/1000000 * surv (z-4.4) < 0.068*D z d*(d-delta z)^2 := by
  rw [← neg_sq (d-delta z)]
  unfold allowance
  rcases le_total z 0 with hh|hh
  · have hγ : 0.06475 ≤ D z d := at_lower.trans (gamma_anti (abs_le.mpr
      ⟨by linarith [hz.1,hd.1],by linarith [hd.2]⟩))
    have hd' : 0.112^2 ≤ (-(d-delta z))^2 := pow_le_pow_left₀ (by norm_num)
      (by linarith [delta_lower z,hd.2]) _
    linarith only [mul_le_mul hγ hd' (by norm_num) (D_pos z d).le, surv_le (z-4.4)]
  let t := z+3.2
  obtain ⟨k,hk,he,hb⟩ := envelope (t:=t)
    ⟨by unfold t; linarith,by unfold t; linarith [hz.2]⟩
  have hγ : γ t ≤ D z d := gamma_anti
    (abs_le.mpr ⟨by unfold t;linarith [hd.1],by unfold t; linarith [hd.2]⟩)
  have he' : B t ≤ -(d-delta z) := by
    unfold B t
    rw [show z+3.2+0.056=z+3.256 by ring]
    linarith only [lower_right hh,hd.2]
  have hv := mul_le_mul hγ (pow_le_pow_left₀ (by positivity) (he.trans he') 2)
    (sq_nonneg _) (D_pos _ _).le
  rw [cancel] at hv
  rw [show t-7.6=z-4.4 by unfold t;ring] at hb
  linarith only [hv,hb,mul_le_mul_of_nonneg_right gamma_zero (sq_nonneg k)]

theorem error_bound {z a b m n : ℝ} (ha : a ≤ 0.198^2*0.010)
    (hb : b ≤ 0.266^2*0.010) (hm : 0 ≤ m+n) (hw : m+n ≤ surv (z-4.4)) :
    0.0135*(m+n)*(a+b) ≤ 15/1000000 * surv (z-4.4) := by
  linarith only [hm,hw,mul_le_mul_of_nonneg_left (add_le_add ha hb) hm]

#print axioms penalty
#print axioms error_bound
end AppendixE.Short
