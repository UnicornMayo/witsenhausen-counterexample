import AAction
noncomputable section
namespace AppendixD
open MeasureTheory AppendixA

def reflect (g : ℝ → ℝ) (x : ℝ) := -g (-x)

theorem reflect_estimator {g : ℝ → ℝ} (hg : Estimator g) : Estimator (reflect g) := by
  obtain ⟨h,K,hK,hb⟩ := hg
  refine ⟨by unfold reflect; fun_prop,K,hK,fun y => ?_⟩
  simpa [reflect] using hb (-y)

theorem reflect_risk (g : ℝ → ℝ) (m : ℝ) : risk (reflect g) (-m) = risk g m := by
  unfold risk
  rw [← integral_neg_eq_self (riskAt (reflect g) (-m))]
  congr 1
  funext y
  simp only [riskAt,err,reflect,neg_add,neg_neg,phi,neg_sq]
  ring

theorem reflect_slope (g : ℝ → ℝ) (m : ℝ) : AppendixA.slope (reflect g) (-m) = -AppendixA.slope g m := by
  unfold AppendixA.slope
  rw [← integral_neg_eq_self (slopeAt (reflect g) (-m)),← integral_neg]
  congr 1
  funext y
  simp only [slopeAt,err,reflect,neg_add,neg_neg,phi,neg_sq]
  ring

theorem reflect_cost (g : ℝ → ℝ) (x s : ℝ) : cost (reflect g) (-x) (-s) = cost g x s := by
  rw [cost,reflect_risk,cost]
  ring

theorem reflect_minimum {g : ℝ → ℝ} {x s : ℝ} (hs : Minimum g x s) :
    Minimum (reflect g) (-x) (-s) := by
  intro v
  rw [reflect_cost]
  have h := reflect_cost g x (-v)
  rw [neg_neg] at h
  exact (hs (-v)).trans h.ge
#print axioms reflect_risk
#print axioms reflect_minimum
end AppendixD
