import DSlopeTrunc
import DScoreSource

/-! The centred third moment on an interval with nonnegative midpoint
is nonnegative. This is the reflected form of the D.3 skew estimate. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD AppendixD.Bayes AppendixD.Switch
set_option maxHeartbeats 1800000

private theorem centered_aux {p b t : ℝ} (hb : 0 < b) :
    (∫ x in -b..b, (x-Trunc.mean p b t)*Trunc.w p t x) = 0 := by
  have hi := Trunc.centered hb p t
  rw [Trunc.M_interval hb,Trunc.M_interval hb] at hi
  simp only [Trunc.raw,pow_one,pow_zero,one_mul] at hi
  simp_rw [sub_mul]
  have hc : Continuous (Trunc.w p t) := by unfold Trunc.w; fun_prop
  rw [intervalIntegral.integral_sub (show IntervalIntegrable (fun x => x*Trunc.w p t x) volume (-b) b from (continuous_id'.mul hc).intervalIntegrable _ _)
    (show IntervalIntegrable (fun x => Trunc.mean p b t * Trunc.w p t x) volume (-b) b from (continuous_const.mul hc).intervalIntegrable _ _),intervalIntegral.integral_const_mul,hi,sub_self]

private theorem skew_aux {p b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (∫ x in -b..b, (x-Trunc.mean p b t)^3*Trunc.w p t x) ≤ 0 := by
  have hi := Trunc.skew_aux hb ht p
  let m := Trunc.mean p b t
  have he (x : ℝ) : ((b-m)^2-(x-m)^2)*(x-m)*Trunc.w p t x =
      (b-m)^2*((x-m)*Trunc.w p t x)-(x-m)^3*Trunc.w p t x := by ring
  change 0 ≤ ∫ x in -b..b, ((b-m)^2-(x-m)^2)*(x-m)*Trunc.w p t x at hi
  have hc : Continuous (Trunc.w p t) := by unfold Trunc.w; fun_prop
  simp_rw [he] at hi
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun x => (b-m)^2*((x-m)*Trunc.w p t x)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => (x-m)^3*Trunc.w p t x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,centered_aux hb,mul_zero,zero_sub] at hi
  exact neg_nonneg.mp hi

def conditionalMean (c b : ℝ) := c-Trunc.mean (1/25) b (c/25)

theorem shift_gaussian (c x : ℝ) :
    γ (c-x) = γ c * Trunc.w (1/25) (c/25) x := by
  rw [sub_eq_add_neg,γ_shift]
  unfold Trunc.w drift
  ring_nf

theorem tilted_integral (c b : ℝ) (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x in Ioc (c-b) (c+b), f x ∂source) =
    γ c * ∫ x in -b..b, f (c-x)*Trunc.w (1/25) (c/25) x := by
  rw [source_set measurableSet_Ioc,←intervalIntegral.integral_of_le (by linarith : c-b ≤ c+b),
    show c+b = c-(-b) by ring,← intervalIntegral.integral_comp_sub_left,
    ←intervalIntegral.integral_const_mul]
  congr 1
  funext x
  rw [shift_gaussian]; ring

theorem mean_skew {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b) :
    conditionalMean c b ∈ Icc (c-b) (c+b) ∧
    (∫ x in Ioc (c-b) (c+b), (x-conditionalMean c b) ∂source) = 0 ∧
    0 ≤ ∫ x in Ioc (c-b) (c+b), (x-conditionalMean c b)^3 ∂source := by
  obtain ⟨h₁,h₂,_⟩ := Trunc.mean_bounds hb (show 0 ≤ c/25 by positivity) (1/25)
  unfold conditionalMean
  refine ⟨⟨by linarith,by linarith⟩,?_,?_⟩
  · rw [tilted_integral _ _ hb]
    have e (x m : ℝ) : (c-x-(c-m))*Trunc.w (1/25) (c/25) x =
        -((x-m)*Trunc.w (1/25) (c/25) x) := by ring
    simp_rw [e,intervalIntegral.integral_neg,centered_aux hb,neg_zero,mul_zero]
  rw [tilted_integral _ _ hb]
  have e (x m : ℝ) : (c-x-(c-m))^3*Trunc.w (1/25) (c/25) x =
        -((x-m)^3*Trunc.w (1/25) (c/25) x) := by ring
  simp_rw [e,intervalIntegral.integral_neg]
  exact mul_nonneg (γ_pos _).le (neg_nonneg.mpr (skew_aux hb (by positivity)))

#print axioms mean_skew
end AppendixE.End.Ref
