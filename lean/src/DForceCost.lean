import DForceReduction
import DTie

/-! From any short minimizing action at the threshold to a lower bound
on the old tail cost minus the new constant control cost. -/
noncomputable section
namespace AppendixD.Force
open MeasureTheory Set Real AppendixA Bayes NormalTail
set_option maxHeartbeats 1200000

def replacement (y t : ℝ) := (1/25)*(y+8.20-t)^2

def gain (x t : ℝ) := 0.04*((4.311-3.80)*(4.311+3.80-2*(t-5*x)) -
    max (t-(5*x+4.311)) 0 ^ 2)

theorem replacement_int (y : ℝ) : Integrable (replacement y) source := by
  apply ((shift_int (y+8.20)).const_mul (1/25)).congr
  refine Filter.Eventually.of_forall fun t => ?_
  unfold replacement
  ring

theorem gain_int (x : ℝ) : Integrable (gain x) source :=
  (((integrable_const _).sub ((state_int.sub (integrable_const (5*x))).const_mul 2)).const_mul
    (4.311-3.80) |>.sub (max_shift_int _)).const_mul _

theorem gain_ge {x : ℝ} (hx : 0 < x) :
    savings x * Q x ≤ ∫ t, gain x t ∂right (5*x) := by
  have h₁ : Integrable (fun t => t-5*x) (right (5*x)) :=
    (state_int.sub (integrable_const (5*x))).restrict
  have h₂ : Integrable (fun t => 4.311+3.80-2*(t-5*x)) (right (5*x)) :=
    (integrable_const _).sub (h₁.const_mul 2)
  unfold gain
  rw [integral_const_mul,integral_sub (h₂.const_mul _) (max_shift_int _).restrict,
    integral_const_mul,integral_sub (integrable_const _) (h₁.const_mul 2),
    integral_const,smul_eq_mul,mass,integral_const_mul]
  unfold savings
  linarith only [tail_mean hx,tail_overshoot hx (by norm_num : (0:ℝ) < 4.311)]

variable {g S : ℝ → ℝ} {y s t : ℝ}

theorem transfer {z w : ℝ} (ht : z ≤ t)
    (h : 0.04*w^2 ≤ cost g z s) :
    0.04*((w-(t-z))^2-max (t-(z+w)) 0 ^ 2) ≤ cost g t s := by
  unfold cost at *
  rcases le_total (t-(z+w)) 0 with hu|hu
  · rw [max_eq_right hu]
    rcases le_total s (z+w) with hs|hs
    · linarith only [h,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs)]
    linarith only [risk_nonneg g s,mul_nonneg (sub_nonneg.mpr hs)
      (by linarith : 0 ≤ s-t+(z+w-t))]
  rw [max_eq_left hu]
  linarith only [risk_nonneg g s,sq_nonneg (s-t)]

theorem threshold (hg : Estimator g) (hy : Accurate g y)
    (he : Short g y (y+4.40) s) (ht : y+4.40 ≤ t) (a : ℝ) :
    gain ((y+4.40)/5) t ≤ cost g t a - replacement y t := by
  have hm := movement (x:=y+4.40) hg hy.stat he.near.le
  rw [add_sub_cancel_left,abs_of_pos (by norm_num),min_eq_left (by norm_num)] at hm
  have hh := transfer (s:=a) (g:=g) (w:=4.311) ht (le_trans (by norm_num) (hm.trans (he.best a)))
  unfold gain replacement
  rw [show 5*((y+4.40)/5)=y+4.40 by ring]
  linarith only [hh]

theorem old_cost (hg : Estimator g) (hy : Accurate g y)
    (he : Short g y (y+4.40) s) (hc : Integrable (fun t => cost g t (S t)) source)
    (hl : 7.50 ≤ y) : savings ((y+4.40)/5)*Q ((y+4.40)/5) ≤
    (∫ t, cost g t (S t) ∂right (y+4.40)) - ∫ t, replacement y t ∂right (y+4.40) := by
  have hi := gain_ge (by linarith : 0 < (y+4.40)/5)
  rw [show 5*((y+4.40)/5)=y+4.40 by ring] at hi
  rw [← integral_sub hc.restrict (replacement_int y).restrict]
  exact hi.trans (integral_mono_ae (gain_int _).restrict
    (hc.restrict.sub (replacement_int y).restrict)
    ((ae_restrict_mem measurableSet_Ici).mono fun t ht => threshold hg hy he ht (S t)))

end AppendixD.Force
