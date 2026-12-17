import DFree
import DShortDerivative
import Radii
import BSpacing

/-! The free translation bound gives a lower bound for the risk on either
side of a stationary action and for the full cost of every nearby action. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB MeasureTheory Set
set_option maxHeartbeats 1500000
variable {g : ℝ → ℝ} {m s x t : ℝ}

theorem stationary_floor (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hu : t^2 ≤ 0.5) : t^2-(t^2)^2 ≤ risk g (m+t) := by
  have he (y : ℝ) : denom mask 0 t y = baseD t y := by simp [denom,baseD]
  have hp (y : ℝ) : 0 < denom mask 0 t y := by
    rw [he]
    obtain ⟨h,h'⟩ := Free.floor_pos (t:=t) (y:=y) (by linarith)
    exact h.trans_le h'
  have hi : Integrable (charge 0 t) volume := by
    unfold charge
    simp only [he]
    exact free_integrable_sq (by linarith)
  have hl : loss mask 0 t = free t := by simp only [loss,free,he]
  have hb := hg.band m t 0 hp hi
  rw [hl,hm] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left (free_half hu) (sq_nonneg t)]

theorem center_floor (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (h : |s-m| ≤ 0.59) : (s-m)^2-((s-m)^2)^2 ≤ risk g s := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  simpa only [add_sub_cancel] using stationary_floor hg hm (t:=s-m) (by linarith)

theorem movement (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (h : |s-m| ≤ 0.59) : 0.0384 * (min |x-m| 4.75)^2 ≤ cost g x s := by
  have hp : |s-m|^2-(|s-m|^2)^2 ≤ risk g s := by
    rw [sq_abs]
    exact center_floor hg hm h
  have hr := Radii.movement (abs_nonneg (x-m)) (by rw [abs_abs]; linarith : |(|s-m|)| ≤ 59/100) hp
  have hh : (|x-m|-|s-m|)^2 ≤ (s-x)^2 := by
    rw [sq_le_sq,abs_sub_comm s x]
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x-m) (s-m)
  rw [show (19/4:ℝ)=4.75 by norm_num] at hr
  unfold cost
  linarith only [hr,hh]

theorem risk_above (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) (hl : 0.59 ≤ s-m) (hu : s-m ≤ 3.6) :
    0.17 < risk g s := by
  by_contra! hs
  have ha : |m-s| ≤ 3.6 := by rw [abs_sub_comm,abs_of_nonneg (by linarith)]; exact hu
  have hc := (gaussian_separation hg (by linarith) (by linarith) ha).convexOn
  have he : m+0.59 ∈ segment ℝ m s := by
    rw [segment_eq_uIcc,uIcc_of_le (by linarith)]
    exact ⟨by linarith,by linarith⟩
  have hb := (hc.le_max_of_mem_segment left_mem_uIcc right_mem_uIcc he).trans (max_le hp hs)
  have hf := stationary_floor hg hm (t:=0.59) (by norm_num)
  linarith only [hb,hf]

#print axioms center_floor
#print axioms movement
#print axioms risk_above
end AppendixD
