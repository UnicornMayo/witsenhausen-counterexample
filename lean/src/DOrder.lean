import BControl
import BSpacing
import DBinary
import DShortFloor

/-! Results for an arbitrary estimator, without optimality of the sender. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set MeasureTheory
set_option maxHeartbeats 900000
variable {g : ℝ → ℝ} {m n s t x y : ℝ}

structure Accurate (g : ℝ → ℝ) (m : ℝ) : Prop where
  stat : AppendixA.slope g m = 0
  low : risk g m ≤ 0.17

theorem Accurate.gap (hm : Accurate g m) (hn : Accurate g n) (hg : Estimator g)
    (h : m < n) : 3.6 < n-m := by
  rw [← abs_of_pos (sub_pos.mpr h),abs_sub_comm]
  exact center_spacing hg hm.stat hn.stat (by linarith [hm.low]) (by linarith [hn.low]) h.ne

theorem Accurate.fixed (hm : Accurate g m) (hg : Estimator g) (hs : Minimum g m s) :
    s = m := by
  have he := hs m
  unfold cost at he
  have hp := hm.low
  have hw : risk g s ≤ risk g m := by linarith [sq_nonneg (s-m)]
  have hd : |s-m| ≤ 3.6 := by
    rw [abs_le]
    constructor <;> nlinarith [risk_nonneg g s]
  have hb := low_risk_close hg (by linarith) (by linarith) hd
  by_contra h
  exact hw.not_gt (strict_increase hg hm.stat (by linarith) hb.le (Ne.symm h))

theorem Accurate.minimum (hm : Accurate g m) (hg : Estimator g) : Minimum g m m := by
  obtain ⟨s,hs⟩ := minimum_exists hg m
  rwa [hm.fixed hg hs] at hs

theorem action_order (hg : Estimator g) (hs : Minimum g x s) (ht : Minimum g y t)
    (h : x < y) : s < t := by
  have ha := hs t
  have hb := ht s
  unfold cost at ha hb
  rcases le_or_gt s t with hst|hst
  · refine hst.lt_of_ne (fun h' => ?_)
    subst t
    linarith only [hs.first hg,ht.first hg,h]
  linarith only [ha,hb,mul_pos (sub_pos.mpr h) (sub_pos.mpr hst)]

theorem Accurate.lb (hm : Accurate g m) (hg : Estimator g) (hs : Minimum g x s)
    (h : m ≤ x) : m ≤ s := by
  rcases h.eq_or_lt with rfl|h
  · exact (hm.fixed hg hs).ge
  exact (action_order hg (hm.minimum hg) hs h).le

theorem Accurate.ub (hm : Accurate g m) (hg : Estimator g) (hs : Minimum g x s)
    (h : x ≤ m) : s ≤ m := by
  rcases h.eq_or_lt with rfl|h
  · exact (hm.fixed hg hs).le
  exact (action_order hg hs (hm.minimum hg) h).le

theorem local_unique (hg : Estimator g) (hs : Minimum g x s) (ht : Minimum g x t)
    (hp : risk g s < 0.31) (hq : risk g t < 0.31) (hd : |s-t| ≤ 3.6) : s = t := by
  by_contra h
  have hc := (gaussian_separation hg (by linarith) (by linarith) hd).2
    left_mem_uIcc right_mem_uIcc h (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have ha := hs (1/2*s+1/2*t)
  have hb := ht (1/2*s+1/2*t)
  unfold cost at ha hb
  linarith only [ha,hb,hc,sq_nonneg (s-t)]

theorem projected_two (hg : Estimator g) (m s : ℝ) :
    pair (fun _ => 2) (s-m) ≤ 2*risk g m + risk (project s m g) s := by
  have hh := project_estimator hg s m
  have hb := pair_le_weighted hh (w:=fun _ => 2) (fun _ => by norm_num)
    measurable_const (z:=m) ((hh.int_risk m).const_mul 2) s
  rw [integral_const_mul] at hb
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left
    (project_risk hg right_mem_uIcc) (by norm_num)) le_rfl)

theorem no_third (hg : Estimator g) (hp : risk g m ≤ 0.17) (hq : risk g n ≤ 0.17)
    (hs : Minimum g x s) (hd : n-m ≤ 8.06) (hl : 3.0225 ≤ s-m) (hr : 3.0225 ≤ n-s) :
    False := by
  have ha : |s-m| = s-m := abs_of_nonneg (by linarith)
  have hb : |s-n| = n-s := abs_sub_comm s n |>.trans (abs_of_nonneg (by linarith))
  have h := binary_balanced (u:=s-m) (v:=s-n) (by linarith) (by linarith) (by linarith)
  have hw : 0.82 < risk g s := by
    linarith only [h,hp,hq,projected_two hg m s,projected_two hg n s,
      project_sum_le hg (show m ≤ s by linarith) (show s ≤ n by linarith)]
  have hm := hs m
  have hn := hs n
  unfold cost at hm hn
  have hm' : 1/25*(s-x)^2+risk g s ≤ 1/25*(m-x)^2+0.17 := by linarith
  have hn' : 1/25*(s-x)^2+risk g s ≤ 1/25*(n-x)^2+0.17 := by linarith
  have hprod : (s-m)*(n-s) ≤ 4.03^2 := by
    linarith only [sq_nonneg (2*s-m-n),pow_le_pow_left₀ (by linarith : 0 ≤ n-m) hd 2]
  linarith only [mul_le_mul_of_nonneg_right hm' (show 0 ≤ n-s by linarith),
    mul_le_mul_of_nonneg_right hn' (show 0 ≤ s-m by linarith),
    mul_pos (show 0 < n-m by linarith)
      (show 0 < risk g s - 0.17 - (s-m)*(n-s)/25 by linarith)]
#print axioms no_third
end AppendixD
