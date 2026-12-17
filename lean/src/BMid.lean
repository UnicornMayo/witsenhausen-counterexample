import BEndpoints

/-! Fixed rational trial data. Bounds for the two inverse square roots and
the nine exponential terms are proof witnesses. Every inequality is
checked from the displayed terms and ordinary rational arithmetic. -/
noncomputable section
namespace AppendixB.Trial
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000


theorem midleft₂ : form 1 0 trial₂ 0.146 (4.18^2) ≤ 2.8202*mass trial₂^2 := by
  unfold trial₂
  refine check (Q:=0.65232) (R:=0.4016) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper_equal (A:=0.64999) (B:=0.64999) ?_ ?_)
    (block_upper_equal (A:=0.33675) (B:=0.33675) ?_ ?_)
    (block_upper_equal (A:=0.24855) (B:=0.24855) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem midright₂ : form 1 0 trial₂ 0.146 (4.2^2) ≤ 2.8202*mass trial₂^2 := by
  unfold trial₂
  refine check (Q:=0.65232) (R:=0.4016) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper_equal (A:=0.65139) (B:=0.65139) ?_ ?_)
    (block_upper_equal (A:=0.3365) (B:=0.3365) ?_ ?_)
    (block_upper_equal (A:=0.24813) (B:=0.24813) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]
#print axioms midright₂
end AppendixB.Trial

namespace AppendixB
open Real AppendixA Trial
set_option maxHeartbeats 1700000

theorem mid_last : 0.476 * 2.8202 < (4.2:ℝ)^2*exp (-(0.146*4.2^2)) := by
  have hx := exp_three (-(0.146*4.2^2)/32)
  have hy := pow_le_pow_left₀ (by norm_num : 0 ≤ 1+ (-(0.146*(4.2:ℝ)^2)/32) +
    (-(0.146*(4.2:ℝ)^2)/32)^2/2 + (-(0.146*(4.2:ℝ)^2)/32)^3/6) hx 32
  rw [← exp_nat_mul,show (↑(32:ℕ):ℝ)*(-(0.146*4.2^2)/32) = -(0.146*4.2^2) by norm_num] at hy
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left hy (sq_nonneg (4.2:ℝ)))

theorem mid_edge {d : ℝ} (hl : 4.18 ≤ |d|) (hu : |d| ≤ 4.2) :
    0.476 < pair (fun _ => 1) d := by
  apply lt_of_lt_of_le _ (endpoint equal good₂ (by norm_num) (by norm_num)
    hl hu midleft₂ midright₂)
  rw [lt_div_iff₀ (by norm_num)]
  apply lt_of_lt_of_le mid_last
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4.18) hl 2
  have h2 := pow_le_pow_left₀ (abs_nonneg d) hu 2
  have hv : (4.2:ℝ)^2 ≤ |d|^2*exp (-(0.146*|d|^2)+0.146*4.2^2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 0.146*|d|^2-1 by linarith),
      mul_le_mul_of_nonneg_left (add_one_le_exp (-(0.146*|d|^2)+0.146*4.2^2)) (sq_nonneg |d|)]
  have h' := mul_le_mul_of_nonneg_right hv (exp_pos (-(0.146*4.2^2))).le
  rwa [mul_assoc,← exp_add,add_neg_cancel_right] at h'

#print axioms mid_edge
end AppendixB
