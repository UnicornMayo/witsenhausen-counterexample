import MOrderedBase

/-! Completing the square for a finite family of targets. At zero total
mass all weights vanish, so the selected value zero of the mean is valid. -/
noncomputable section
namespace MainPaper.Ordered
open Finset
set_option maxHeartbeats 1500000

theorem average_identity (w g : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ℕ) :
    (∑ i ∈ s, w i * g i) = mass w s * mean w g s := by
  by_cases h : mass w s = 0
  · rw [h, zero_mul]
    have hzero := (sum_eq_zero_iff_of_nonneg (s:=s) (fun i _ => hw i)).mp h
    exact sum_eq_zero fun i hi => mul_eq_zero_of_left (hzero i hi) _
  rw [mean,mul_div_cancel₀ _ h]

theorem loss_split (w g : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ℕ) (t : ℝ) :
    loss w g s t = best w g s + mass w s * (mean w g s - t)^2 := by
  let h := mean w g s
  calc
    _ = ∑ i ∈ s, (w i * (g i-h)^2 + w i * (t^2-h^2) + (w i*g i) * (2*(h-t))) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,average_identity w g hw s]
      change best w g s + mass w s * (t^2-h^2) + mass w s * h * (2*(h-t)) =
        best w g s + mass w s * (h-t)^2
      ring

theorem minimum (w g : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ℕ) :
    IsLeast (Set.range (loss w g s)) (best w g s) := by
  refine ⟨⟨mean w g s,rfl⟩,?_⟩
  rintro _ ⟨t,rfl⟩
  rw [loss_split w g hw]
  exact le_add_of_nonneg_right (mul_nonneg (sum_nonneg (fun i _ => hw i)) (sq_nonneg _))

private theorem three_split {u m v : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (x h y R t : ℝ) :
    R + m*(h-t)^2 + u*(x-t)^2 + v*(y-t)^2 =
      R + (u*m*(h-x)^2 + m*v*(y-h)^2 + u*v*(y-x)^2)/(u+m+v) +
      (u+m+v)*(t-(u*x+m*h+v*y)/(u+m+v))^2 := by
  by_cases he : u+m+v = 0
  · have hu' : u = 0 := by linarith
    have hm' : m = 0 := by linarith
    have hv' : v = 0 := by linarith
    simp [hu',hm',hv']
  field_simp
  ring

theorem three_minimum {u m v : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (x h y R : ℝ) :
    IsLeast (Set.range fun t => R + m*(h-t)^2 + u*(x-t)^2 + v*(y-t)^2)
      (R + (u*m*(h-x)^2 + m*v*(y-h)^2 + u*v*(y-x)^2)/(u+m+v)) := by
  constructor
  · refine ⟨(u*x+m*h+v*y)/(u+m+v),?_⟩
    dsimp only
    rw [three_split hu hm hv,sub_self]
    ring
  rintro _ ⟨t,rfl⟩
  dsimp only
  rw [three_split hu hm hv]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

#print axioms minimum
#print axioms three_minimum
end MainPaper.Ordered
