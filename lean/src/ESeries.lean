import EStateLaw

/-! Normalized Gaussian moments on an oriented interval. The signs
of the interval width and the affine scale are unrestricted. -/
noncomputable section
namespace AppendixE.Series
open Real Set MeasureTheory
set_option maxHeartbeats 2500000

def moments (z w d : ℝ) (i : ℕ) := (∫ x in w..w+d, (x-z)^i * γ x) / γ z

def shift (M : ℕ → ℝ) (h k : ℝ) (i : ℕ) :=
  (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*M j*(-h)^(i-j))*k^i

theorem shifted (z w d h k : ℝ) (i : ℕ) :
    shift (moments z w d) h k i = (∫ x in w..w+d, (k*((x-z)-h))^i*γ x)/γ z := by
  let f (j : ℕ) (x : ℝ) := (i.choose j:ℝ)*((x-z)^j*γ x)*(-h)^(i-j)
  have hi (j : ℕ) (_ : j ∈ Finset.range (i+1)) : IntervalIntegrable (f j) volume w (w+d) := by
    have := gammaCont
    exact Continuous.intervalIntegrable (by unfold f;fun_prop) _ _
  have he (x : ℝ) : (k*((x-z)-h))^i*γ x = (∑ j ∈ Finset.range (i+1), f j x)*k^i := by
    rw [mul_pow,sub_eq_add_neg (x-z),add_pow,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_finsetSum hi,shift,
    Finset.sum_mul,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f moments
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  ring

#print axioms shifted
end AppendixE.Series
