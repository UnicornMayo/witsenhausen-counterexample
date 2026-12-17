import EHCEngine
import EHCPi
import ESeriesHeatSec

/-! The universal constants and all fifteen secant coefficients. -/
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

open Real Thermal AppendixA

theorem pi_hit : Hit pi0 π := by
  norm_num [Hit,val,pi0,D]
  constructor <;> linarith only [pi_low,pi_high]

theorem phi_hit : Hit p0 (phi 0) := by
  have h : 0 < √(2*π) := by positivity
  rw [Hit,phi]
  norm_num only [zero_pow,neg_zero,zero_div,exp_zero]
  rw [le_div_iff₀ h,div_le_iff₀ h]
  have hl : 0 < val p0.lo := by norm_num [val,p0,D]
  have hu : 0 < val p0.hi := by norm_num [val,p0,D]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    norm_num [val,p0,D]
    linarith only [pi_high]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  norm_num [val,p0,D]
  linarith only [pi_low]

theorem mu_first : μ 1=2*phi 0 := by
  rw [mu_one,phi]
  norm_num only [zero_pow,neg_zero,zero_div,exp_zero]
  rw [←sq_eq_sq₀ (by positivity) (by positivity),sq_sqrt (by positivity)]
  field_simp
  rw [sq_sqrt (by positivity)]

theorem sec_checked : ((List.range 15).all fun i => (secCalc i).subset (sec i))=true := by
  decide +kernel

theorem sec_hit (i : ℕ) (hi : i < 15) : Hit (sec i) (secCoeff i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    refine Hit.weaken (a:=secCalc i) ?_
      (List.all_eq_true.mp sec_checked i (List.mem_range.mpr hi))
    by_cases h : i=0
    · subst i
      rw [secCalc,ite_eq_left rfl,sec_zero]
      exact pi_hit
    rw [secCalc,ite_eq_right h,sec_step i (Nat.pos_of_ne_zero h)]
    apply Hit.neg
    apply Hit.sum
    intro j hj
    exact (((one.neg.pow (j+1)).mul (pi_hit.pow (2*(j+1)))).mul
      (ih (i-(j+1)) (by omega) (by omega))).div (Nat.factorial_pos _)

#print axioms phi_hit
#print axioms sec_hit
end AppendixE.Series.Numeric
