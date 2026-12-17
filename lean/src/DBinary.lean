import DBinaryTrials
import DBinaryWalls
import BBounds

/-! Weighted Gaussian binary estimates for the short/distant dichotomy
and for exclusion of an intervening minimizing action. The sum estimate
uses one affine lower bound on the central interval and another on the
two exterior intervals. All estimates allow arbitrary signed spacings. -/
noncomputable section
namespace AppendixD
open AppendixB
set_option maxHeartbeats 1600000
namespace Binary

theorem left {d : ℝ} (hl : 3.0225 ≤ |d|) (hu : |d| ≤ 3.45) :
    2.6441-0.47*|d| < pair (fun _ => 2) d ∧ 1.043 < pair (fun _ => 2) d := by
  have h := (support₃ hl hu).trans_le (range₃ hl hu)
  constructor <;> linarith only [hl,hu,h]

theorem middle {d : ℝ} (hl : 3.45 ≤ |d|) (hu : |d| ≤ 4.61) :
    2.78515-0.505*|d| < pair (fun _ => 2) d := by
  rcases le_total |d| 3.8 with h|h
  · exact (support₄ hl h).trans_le (range₄ hl h)
  exact (support₅ h hu).trans_le (range₅ h hu)

theorem middle_clip {d : ℝ} (hl : 3.0225 ≤ |d|) (hu : |d| ≤ 4.61) :
    2.78515-0.505*max 3.45 |d| < pair (fun _ => 2) d := by
  rcases le_total |d| 3.45 with h|h
  · rw [max_eq_left h]
    linarith only [(left hl h).2]
  rw [max_eq_right h]
  exact middle h hu

theorem exterior {u v : ℝ} (hu : 3.0225 ≤ |u|) (hv : 4.61 ≤ |v|)
    (hs : |u|+|v| ≤ 8.06) : 1.50 < pair (fun _ => 2) u + pair (fun _ => 2) v := by
  have h : |v| ≤ 5.0375 := by linarith
  have h₁ := (left hu (by linarith)).1
  have h₂ := (support₆ hv h).trans_le (range₆ hv h)
  linarith only [hs,h₁,h₂]

end Binary

theorem binary_short {t : ℝ} (hl : 1.5 ≤ |t|) (hu : |t| ≤ 3.0225) :
    0.5525+0.04*|t| * (8.80-|t|) < pair (fun _ => 9/4) t := by
  rcases le_total |t| 2.25 with h|h
  · linarith only [(Binary.support₁ hl h).trans_le (Binary.range₁ hl h),sq_nonneg (|t|-1.5)]
  linarith only [(Binary.support₂ h hu).trans_le (Binary.range₂ h hu),sq_nonneg (|t|-3)]

theorem binary_distant {t : ℝ} (hl : 3.0225 ≤ |t|) :
    0.34+0.04*|t| * (4.40-|t|) < pair (fun _ => 1) t := by
  rcases le_total 4.2 |t| with h|h
  · linarith only [distant_quadratic h]
  apply lt_of_le_of_lt _ (one_wall (d:=t) (by linarith))
  exact le_min (by linarith only [sq_nonneg (|t|-2.2)])
    (by linarith only [sq_nonneg (|t|-4.2),h])

theorem binary_balanced {u v : ℝ} (hu : 3.0225 ≤ |u|) (hv : 3.0225 ≤ |v|)
    (hs : |u|+|v| ≤ 8.06) :
    1.50 < pair (fun _ => 2) u + pair (fun _ => 2) v := by
  rcases le_total 4.61 |v| with h|h
  · exact Binary.exterior hu h hs
  rcases le_total 4.61 |u| with k|k
  · rw [add_comm]
    exact Binary.exterior hv k (by linarith)
  have ht : max 3.45 |u| + max 3.45 |v| ≤ 8.06 := by
    rcases le_total 3.45 |u| with a|a <;> rcases le_total 3.45 |v| with b|b <;>
      simp only [max_eq_left,max_eq_right,a,b] <;> linarith
  linarith only [ht,Binary.middle_clip hu k,Binary.middle_clip hv h]

theorem binary_midpoint : 0.750 < pair (fun _ => 2) 4.03 := by
  linarith only [Binary.middle (d:=4.03) (by norm_num) (by norm_num) |>.trans_le le_rfl,
    abs_of_pos (by norm_num : (0:ℝ) < 4.03)]

#print axioms binary_short
#print axioms binary_distant
#print axioms binary_balanced
#print axioms binary_midpoint
end AppendixD
