import ALogMajor

/-! The exact four rounding remainders and all nine final coefficients. -/
noncomputable section
namespace AppendixA.LogIntegral
open Real MeasureTheory Set
set_option maxHeartbeats 2500000

def R (a : ℝ) := 334+706.7*a+492.9*a^2+110.8*a^3

theorem rounding (a : ℝ) :
    R a-(mn a*Np a+mp a*Nn a) =
    1201177/244571250+425354101/7043652000*a+10887293/170755200*a^2+1347/49280*a^3 := by
  unfold R mn mp d Np Nn
  ring

theorem coefficients (a : ℝ) :
    3.12*(mp a*mn a*D a^2)^2-(a+3/4)*w a*R a^2 =
    1325973/15625+17390591/62500*a+550839847/250000*a^2+5366783269/1000000*a^3+
    2747553351/500000*a^4+529485273/200000*a^5+6004433/10000*a^6+
    50023/500*a^7+1333/50*a^8 := by
  unfold R mp d mn D w
  ring

theorem coefficients_gt :
    (26:ℝ)<1325973/15625 ∧ (26:ℝ)<17390591/62500 ∧ (26:ℝ)<550839847/250000 ∧
    (26:ℝ)<5366783269/1000000 ∧ (26:ℝ)<2747553351/500000 ∧
    (26:ℝ)<529485273/200000 ∧ (26:ℝ)<6004433/10000 ∧
    (26:ℝ)<50023/500 ∧ (26:ℝ)<1333/50 := by norm_num

variable {a : ℝ}

theorem I_pos (ha : 0 ≤ a) : 0 < I a := by
  have hc : Continuous (fun z : ℝ => 1/q a z) :=
    Continuous.div continuous_const (by unfold q; fun_prop) (fun z => (q_pos ha z).ne')
  exact integral_pos_of_integrable_nonneg_nonzero hc (q_integrable ha)
    (fun z => (one_div_pos.mpr (q_pos ha z)).le) (x:=0) (one_div_pos.mpr (q_pos ha 0)).ne'

theorem rounded (ha : 0 ≤ a) :
    mp a*mn a*D a^2*I a ≤ √(w a)*R a := by
  apply (major_bound ha).trans
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [← sub_nonneg,rounding]
  positivity

theorem bound (ha : 0 ≤ a) : (a+3/4)*I a^2 < 3.12 := by
  have hp : 0 < mp a*mn a*D a^2 := mul_pos (mul_pos (mp_pos ha) (mn_pos ha))
    (pow_pos (D_pos ha) 2)
  have he : (a+3/4)*w a*R a^2 < 3.12*(mp a*mn a*D a^2)^2 := by
    rw [← sub_pos,coefficients]
    positivity
  have hr := pow_le_pow_left₀ (mul_pos hp (I_pos ha)).le (rounded ha) 2
  rw [mul_pow,mul_pow (√(w a)),sq_sqrt (w_pos ha).le] at hr
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (mp a*mn a*D a^2)^2 by positivity)
  apply lt_of_le_of_lt _ he
  linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ a+3/4 by positivity)]

#print axioms coefficients_gt
#print axioms coefficients
#print axioms rounding
#print axioms bound
end AppendixA.LogIntegral
