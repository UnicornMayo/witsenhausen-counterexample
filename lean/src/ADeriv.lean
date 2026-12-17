import ACurve
import AFreeMoments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Move the action parameter from the observation to the Gaussian density
before differentiating. A common integrable quartic envelope controls both
derivatives on each bounded action interval. -/
noncomputable section
namespace AppendixA
open MeasureTheory Real Filter Set Topology
set_option maxHeartbeats 1300000
namespace Param

def R (g : ℝ → ℝ) (s y : ℝ) := riskAt g s (y-s)
def D (g : ℝ → ℝ) (s y : ℝ) := slopeAt g s (y-s)
def T (g : ℝ → ℝ) (s y : ℝ) := curveAt g s (y-s)

theorem shift (g : ℝ → ℝ) (s y : ℝ) : err g s (y-s) = g y - s := by
  simp only [err,add_sub_cancel]

theorem d1 (g : ℝ → ℝ) (s y : ℝ) : HasDerivAt (R g · y) (D g s y) s := by
  simp only [R,D,riskAt,slopeAt,shift]
  have h := (((hasDerivAt_id' s).const_sub (g y)).pow 2).mul
    ((Free.dphi (y-s)).comp s ((hasDerivAt_id' s).const_sub y))
  convert h using 1 <;> try rfl
  norm_num
  ring

theorem d2 (g : ℝ → ℝ) (s y : ℝ) : HasDerivAt (D g · y) (T g s y) s := by
  simp only [D,T,slopeAt,curveAt,shift]
  have h1 := (hasDerivAt_id' s).const_sub (g y)
  have h2 := (hasDerivAt_id' s).const_sub y
  have h := ((h2.mul (h1.pow 2)).sub (h1.const_mul 2)).mul
    ((Free.dphi (y-s)).comp s h2)
  convert h using 1 <;> try rfl
  norm_num
  ring

theorem polynomial {u v E : ℝ} (ht : 1 ≤ E) (hu : u^2 ≤ E) (hv : v^2 ≤ E) :
    |u*v^2-2*v| ≤ 8*E^2 ∧ |(u^2-1)*v^2-4*u*v+2| ≤ 8*E^2 := by
  have hu1 : |u| ≤ E := by nlinarith [sq_abs u,abs_nonneg u]
  have hv1 : |v| ≤ E := by nlinarith [sq_abs v,abs_nonneg v]
  have hp : 0 ≤ E := by linarith
  have hh : |u*v^2| ≤ E^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg v),pow_two E]
    exact mul_le_mul hu1 hv (sq_nonneg _) hp
  have hx : |u*v| ≤ E^2 := by
    rw [abs_mul,pow_two E]
    exact mul_le_mul hu1 hv1 (abs_nonneg _) hp
  have hy : u^2*v^2 ≤ E^2 := by
    rw [pow_two E]
    exact mul_le_mul hu hv (sq_nonneg _) hp
  have hz := mul_nonneg (sq_nonneg u) (sq_nonneg v)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  obtain ⟨h₃,h₄⟩ := abs_le.mp hx
  obtain ⟨h₅,h₆⟩ := abs_le.mp hv1
  have he : E ≤ E^2 := by nlinarith
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith [sq_nonneg v]

theorem kernel_int (n : ℕ) :
    Integrable (fun y : ℝ => y^n*exp (-(1/4)*y^2)) volume := by
  simpa only [rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq
    (by norm_num : (0:ℝ)<1/4) (show (-1:ℝ)<(n:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem weight_int (k C : ℝ) : Integrable
    (fun y : ℝ => 8*(k*(1+y^2))^2*(C*exp (-(1/4)*y^2))) volume := by
  have hi := ((kernel_int 0).add ((kernel_int 2).const_mul 2)).add (kernel_int 4)
  apply (hi.const_mul (8*k^2*C)).congr
  filter_upwards with y
  simp only [Pi.add_apply]
  ring

theorem dominate {g : ℝ → ℝ} (hg : Estimator g) (x : ℝ) :
    ∃ w : ℝ → ℝ, Integrable w volume ∧ ∀ y s : ℝ, s ∈ Metric.ball x 1 →
      ‖D g s y‖ ≤ w y ∧ ‖T g s y‖ ≤ w y := by
  obtain ⟨k,hk,hb⟩ := hg.err_sq 0
  simp only [err,zero_add,sub_zero] at hb
  let H := (|x|+1)^2
  let K := 2*(1+k+H)
  let C := exp (H/2)/√(2*π)
  have hH : 0 ≤ H := sq_nonneg _
  refine ⟨_,weight_int K C,fun y s hs => ?_⟩
  have hs' : s^2 ≤ H := by
    rw [Metric.mem_ball,Real.dist_eq] at hs
    have h1 : |s| ≤ |x|+1 := by linarith [abs_sub_abs_le_abs_sub s x]
    simpa only [H,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  let E := K*(1+y^2)
  have hK : 1 ≤ K := by unfold K; linarith
  have hE : 1 ≤ E := one_le_mul_of_one_le_of_one_le hK (by nlinarith)
  have hU : (y-s)^2 ≤ E := by
    unfold E K
    nlinarith [sq_nonneg (y+s),mul_nonneg hk (sq_nonneg y),mul_nonneg hH (sq_nonneg y)]
  have hV : (g y-s)^2 ≤ E := by
    unfold E K
    nlinarith [sq_nonneg (g y+s),hb y,mul_nonneg hH (sq_nonneg y)]
  have hp : phi (y-s) ≤ C * exp (-(1/4)*y^2) := by
    unfold C phi
    rw [div_mul_eq_mul_div,← exp_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply exp_le_exp.mpr
    nlinarith [sq_nonneg (y-2*s)]
  obtain ⟨hd,ht⟩ := polynomial hE hU hV
  simp only [D,T,slopeAt,curveAt,shift,Real.norm_eq_abs,abs_mul,abs_of_pos (phi_pos _)]
  exact ⟨mul_le_mul hd hp (phi_pos _).le (by positivity),mul_le_mul ht hp (phi_pos _).le (by positivity)⟩

end Param

namespace Estimator
open Param
variable {g : ℝ → ℝ} (hg : Estimator g)
include hg

theorem risk_diff (x : ℝ) : HasDerivAt (risk g) (slope g x) x := by
  obtain ⟨w,hi,hw⟩ := dominate hg x
  have hm (s : ℝ) : Integrable (R g s) volume := (hg.int_risk s).comp_sub_right s
  have hd : Integrable (D g x) volume := (hg.int_slope x).comp_sub_right x
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=R g) (F':=D g)
    (Metric.ball_mem_nhds x zero_lt_one) (.of_forall fun s => (hm s).aestronglyMeasurable)
    (hm x) hd.aestronglyMeasurable (.of_forall fun y s hs => (hw y s hs).1)
    hi (.of_forall fun y s _ => d1 g s y)
  simpa only [R,D,integral_sub_right_eq_self,risk,slope] using! hh.2

theorem slope_and_curve (x : ℝ) : Integrable (T g x) volume ∧ HasDerivAt (slope g) (curve g x) x := by
  obtain ⟨w,hi,hw⟩ := dominate hg x
  have hm (s : ℝ) : Integrable (D g s) volume := (hg.int_slope s).comp_sub_right s
  have ht : Measurable (T g x) := by
    have mg := hg.measurable
    unfold T curveAt err phi
    fun_prop
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=D g) (F':=T g)
    (Metric.ball_mem_nhds x zero_lt_one) (.of_forall fun s => (hm s).aestronglyMeasurable)
    (hm x) ht.aestronglyMeasurable (.of_forall fun y s hs => (hw y s hs).2)
    hi (.of_forall fun y s _ => d2 g s y)
  refine ⟨hh.1,?_⟩
  simpa only [T,D,integral_sub_right_eq_self,curve,slope] using! hh.2

theorem slope_diff (x : ℝ) : HasDerivAt (slope g) (curve g x) x := (hg.slope_and_curve x).2

theorem int_curve (s : ℝ) : Integrable (curveAt g s) volume := by
  simpa only [Param.T,add_sub_cancel_right] using (hg.slope_and_curve s).1.comp_add_right s

#print axioms risk_diff
#print axioms slope_diff
#print axioms int_curve
end Estimator
end AppendixA
