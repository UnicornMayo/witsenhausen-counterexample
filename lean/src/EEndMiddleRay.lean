import EEndMiddle

/-! Exact integration of the two alternatives for exterior credit.
Cut motion past the end of the middle window is treated by monotonicity
in the first comparison site. -/
noncomputable section
namespace AppendixE.End.Ref.Mid
open MeasureTheory Real Set AppendixD.Bayes
set_option maxHeartbeats 2400000

def ray (z x t : ℝ) :=
  min (0.17+0.04*(max (h z x-t) 0)^2) (0.04*(max (d z-t) 0)^2)
def I (z x : ℝ) := (0.17-0.000036)*tail x+keep x (h z x)-
  0.08*w z x*excess (cut z x)-keep (d z) (d z)

variable {z x : ℝ}

theorem ray_formula (hx : Window z x) (t : ℝ) :
    ray z x t = 0.17+0.04*(t-h z x)^2-
      0.08*w z x*(Ioi (cut z x)).indicator (fun y => y-cut z x) t-
      0.04*(Ioi (d z)).indicator (fun y => (y-d z)^2) t := by
  obtain ⟨_,hc,hd,_⟩ := hx.order
  have hp : 0 < w z x := by linarith [hx.gap.2.2.1]
  have he : 0.17+0.04*(t-h z x)^2-0.08*w z x*(t-cut z x)=0.04*(d z-t)^2 := by
    unfold cut
    field_simp
    unfold w
    ring
  unfold ray
  rcases _root_.le_total t (cut z x) with ht|ht
  · rw [indicator_of_notMem (show t ∉ Ioi (cut z x) from not_lt.mpr ht),
      indicator_of_notMem (show t ∉ Ioi (d z) from not_lt.mpr (ht.trans (hc.trans hd))),
      max_eq_left (by linarith),max_eq_left (by linarith),min_eq_left]
    · ring
    linarith only [he,mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr ht)]
  have hcut : (Ioi (cut z x)).indicator (fun y => y-cut z x) t=t-cut z x := by
    rcases ht.eq_or_lt with h|h
    · subst t;simp
    exact indicator_of_mem h _
  rw [hcut,he]
  rcases _root_.le_total t (d z) with ht'|ht'
  · rw [indicator_of_notMem (show t ∉ Ioi (d z) from not_lt.mpr ht'),
      mul_zero,sub_zero,max_eq_left (sub_nonneg.mpr ht'),min_eq_right]
    rcases _root_.le_total t (h z x) with hy|hy
    · rw [max_eq_left (sub_nonneg.mpr hy)]
      linarith only [he,mul_nonneg hp.le (sub_nonneg.mpr ht)]
    rw [max_eq_right (sub_nonpos.mpr hy)]
    have hs : d z-t ≤ 1.80 := by have hv := hx.gap.2.2.2;unfold w at hv;linarith
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr ht') hs 2]
  have hd' : (Ioi (d z)).indicator (fun y => (y-d z)^2) t=(t-d z)^2 := by
    rcases ht'.eq_or_lt with h|h
    · subst t;simp
    exact indicator_of_mem h _
  rw [hd',max_eq_right (sub_nonpos.mpr (hd.trans ht')),max_eq_right (sub_nonpos.mpr ht')]
  norm_num
  ring

theorem int_ray (z x : ℝ) : Integrable (ray z x) source := by
  have hc : Continuous (ray z x) := by unfold ray;fun_prop
  apply ((AppendixD.Force.shift_int (d z)).const_mul (0.04:ℝ)).mono' hc.aestronglyMeasurable
  refine .of_forall fun t => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold ray;positivity)]
  apply le_trans (min_le_right _ _)
  rcases _root_.le_total t (d z) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)];ring_nf;exact le_rfl
  rw [max_eq_right (sub_nonpos.mpr h)]
  nlinarith [sq_nonneg (t-d z)]

theorem ray_integral (hx : Window z x) :
    (∫ t in Ioi x, ray z x t ∂source)-0.000036*tail x=I z x := by
  have hj := (AppendixD.Force.shift_int (h z x)).const_mul (0.04:ℝ)
  have hk := ((first_int (cut z x)).indicator (measurableSet_Ioi (a:=cut z x))).const_mul (0.08*w z x)
  have hl := ((AppendixD.Force.shift_int (d z)).indicator (measurableSet_Ioi (a:=d z))).const_mul (0.04:ℝ)
  have hm : Integrable (fun t => 0.17+0.04*(t-h z x)^2) source := (integrable_const _).add hj
  have hn : Integrable (fun t => 0.17+0.04*(t-h z x)^2-
      0.08*w z x*(Ioi (cut z x)).indicator (fun y => y-cut z x) t) source := hm.sub hk
  have h₁ := hx.order.1
  have h₂ := h₁.trans (hx.order.2.1.trans hx.order.2.2.1)
  simp_rw [ray_formula hx]
  rw [integral_sub hn.integrableOn hl.integrableOn,integral_sub hm.integrableOn hk.integrableOn,
      integral_add (integrable_const _) hj.integrableOn,setIntegral_const,smul_eq_mul,
      integral_const_mul,integral_const_mul,integral_const_mul,
      setIntegral_indicator measurableSet_Ioi,setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi h₁),inter_eq_right.mpr (Ioi_subset_Ioi h₂)]
  unfold I tail keep excess
  ring

theorem ext (hu : z < 17) (x : ℝ) :
    Price.exterior z x = (∫ t in Ioi x, ray z x t ∂source)-0.000036*tail x := by
  simp only [Price.exterior,ite_eq_left hu,tail_surv]
  congr 1
  rw [AppendixD.Force.gamma_int measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    AppendixD.Force.gamma_int measurableSet_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [ray,d,h,slope]
  rw [show z+5.145+0.052*z+(0.277+0.0008*z)*(x-z)-t =
    5.145+0.052*z+(0.277+0.0008*z)*(x-z)-(t-z) by ring,
    show z+7.93-t=7.93-(t-z) by ring]

theorem exterior_eq (hx : Window z x) : Price.exterior z x=I z x :=
  (ext hx.high x).trans (ray_integral hx)

#print axioms exterior_eq
end AppendixE.End.Ref.Mid
