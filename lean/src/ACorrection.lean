import APoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
def AppendixA.mass (t y : ℝ) := y^2 * AppendixA.phi y / AppendixA.M t y

namespace AppendixA.Center
open Real Set MeasureTheory
set_option maxHeartbeats 1600000

def invWeight (t z : ℝ) := exp z * (exp (5-2*z)/t^2+z-(6.2-16*t))

theorem inverse_mono {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) :
    AntitoneOn (invWeight t) (Icc 0 2) := by
  have df (x : ℝ) : HasDerivAt (invWeight t)
      (exp x * (x-(6.2-16*t)+1-exp (5-2*x)/t^2)) x := by
    have v := hasDerivAt_id' x
    refine (v.exp.mul (((((v.const_mul 2).const_sub 5).exp.div_const (t^2)).add v).sub_const
      (6.2-16*t))).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun x _ => (df x).continuousAt.continuousWithinAt
  · exact fun x _ => (df x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(df x).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (exp_pos x).le (sub_nonpos.mpr ?_)
    have ha := (interior_subset hx).2
    have he := Real.exp_le_exp.mpr (by linarith : 1 ≤ 5-2*x)
    apply le_trans (b:=5) (by linarith)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [exp_one_gt_d9]

theorem ratio_mono {t y z : ℝ} (ht : 0 < t) (hu : t ≤ 0.46)
    (hy : y^2 ≤ z^2) (hz : z^2 ≤ 4) :
    phi y / M t y ≤ phi z / M t z := by
  have hi (x : ℝ) :
      phi x / M t x = 1 / (√(2*π) * invWeight t (x^2/2)) := by
    unfold phi M invWeight
    rw [neg_div,exp_neg,show 5-2*(x^2/2) = 5-x^2 by ring]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hi y,hi z]
  have hz' : 0 < invWeight t (z^2/2) := by
    unfold invWeight
    rw [show 5-2*(z^2/2) = 5-z^2 by ring]
    exact mul_pos (exp_pos _) (Pair.M_pos ht z)
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (inverse_mono ht hu ⟨by positivity,by linarith⟩ ⟨by positivity,by linarith⟩
      (by linarith)) (by positivity))

def correction (y : ℝ) := (Icc (-2:ℝ) 2).indicator (fun x => 1-3*x^2/4) y
def scalar (t : ℝ) := 1.25*coeff t*(t^2/2)^2/t^2
def adjust (t : ℝ) := scalar t * (phi (√(4/3)) / M t (√(4/3)))

theorem corr_integral : Integrable correction volume ∧ (∫ y, correction y) = 0 := by
  have h : Continuous (fun x : ℝ => 1-3*x^2/4) := by fun_prop
  have e (x : ℝ) : HasDerivAt (fun u => u-u^3/4) (1-3*x^2/4) x := by
    have v := hasDerivAt_id' x
    exact (v.sub ((v.pow 3).div_const 4)).congr_deriv (by norm_num)
  refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr h.integrableOn_Icc,?_⟩
  change (∫ y : ℝ, (Icc (-2:ℝ) 2).indicator (fun x => 1-3*x^2/4) y) = 0
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => e x) (h.intervalIntegrable _ _)]
  norm_num

theorem corr_bound {t y : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (hy : y^2 ≤ 4) :
    (excess t y+excess t (-y))/2 * phi y ≤
    1.062*coeff t * mass t y + adjust t * correction y := by
  have hc := paired_central ht hu hy
  have hφ : 0 ≤ phi y := by unfold phi; positivity
  refine (mul_le_mul_of_nonneg_right hc hφ).trans ?_
  have hb := coeff_pos t ht hu
  have hs : 0 ≤ scalar t := by unfold scalar; positivity
  have hz : (√(4/3:ℝ))^2 = 4/3 := Real.sq_sqrt (by norm_num)
  have hm : (phi y / M t y)*(1-3*y^2/4) ≤
      (phi (√(4/3)) / M t (√(4/3)))*(1-3*y^2/4) := by
    rcases le_total (y^2) (4/3) with hf|hf
    · exact mul_le_mul_of_nonneg_right (ratio_mono ht hu (hf.trans hz.ge) (by linarith))
        (by linarith)
    · exact mul_le_mul_of_nonpos_right (ratio_mono ht hu (hz.le.trans hf) hy) (by linarith)
  rw [correction,Set.indicator_of_mem (show y ∈ Icc (-2:ℝ) 2 from ⟨by nlinarith,by nlinarith⟩)]
  unfold mass adjust
  have he := mul_le_mul_of_nonneg_left hm hs
  unfold scalar at he ⊢
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

#print axioms corr_bound
#print axioms corr_integral
end AppendixA.Center
