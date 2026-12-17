import ESeriesHeatApply
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Subtract the Laplace density from the logistic kernel. The
remainder has absolute moments with exponential rate 3/2. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

open Space
def lap (r t : ℝ) := exp (-(r*|t|))
def residual (t : ℝ) := K t-lap (1/2) t

theorem absMoment {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (∫ t, |t|^n * lap r t) = 2*((1/r)^(n+1)*n.factorial) := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (n:ℝ)+1 by positivity) hr
  rw [Gamma_nat_eq_factorial,add_sub_cancel_right,
    show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by norm_cast,Real.rpow_natCast] at he
  simp_rw [Real.rpow_natCast] at he
  exact (integral_comp_abs (f:=fun t => t^n*exp (-(r*t)))).trans (congrArg (2*·) he)

theorem absInt {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Integrable (fun t => |t|^n * lap r t) volume :=
  Integrable.of_integral_ne_zero (by rw [absMoment hr];positivity)

theorem lap_int {r : ℝ} (hr : 0 < r) : Integrable (lap r) volume := by
  simpa using absInt hr 0

theorem lap_pos (r t : ℝ) : 0 < lap r t := exp_pos _

theorem lap_half (t : ℝ) : K t = lap (1/2) t/(1+lap (1/2) t ^2) := by
  rw [←K_abs,K,lap,show -(1/2*|t|) = -|t|/2 by ring]

theorem lap_bound (t : ℝ) : K t ≤ lap (1/2) t := by
  rw [lap_half]
  exact div_le_self (lap_pos _ _).le (le_add_of_nonneg_right (sq_nonneg _))

theorem res_bound (t : ℝ) : |residual t| ≤ lap (3/2) t := by
  have hp := lap_pos (1/2) t
  have he : lap (3/2) t = (lap (1/2) t)^3 := by
    unfold lap
    rw [←exp_nat_mul];congr 1;push_cast;ring
  rw [residual,abs_of_nonpos (sub_nonpos.mpr (lap_bound t)),lap_half,he]
  have hm : 0 < 1+lap (1/2) t^2 := by positivity
  field_simp
  linarith only [pow_nonneg hp.le 4]

theorem res_cont : Continuous residual := K_cont.sub (by unfold lap;fun_prop)

theorem res_int (n : ℕ) : Integrable (fun t => t^n*residual t) volume := by
  refine Integrable.mono' (absInt (by norm_num : (0:ℝ)<3/2) n)
    (((continuous_id'.pow n).mul res_cont).aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (res_bound _) (by positivity)

theorem K_int (n : ℕ) : Integrable (fun t => t^n*K t) volume := by
  refine Integrable.mono' (absInt (by norm_num : (0:ℝ)<1/2) n)
    (((continuous_id'.pow n).mul K_cont).aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (K_pos _)]
  exact mul_le_mul_of_nonneg_left (lap_bound _) (by positivity)

#print axioms absMoment
#print axioms res_bound
end AppendixE.Series.Thermal
