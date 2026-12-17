import EFitTerminalTests
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Explicit oriented Taylor enclosures, including the negative half-axis. -/
noncomputable section
namespace AppendixE.Fit.Gauge
open Real MeasureTheory Set
set_option maxHeartbeats 2200000

def pol (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range (n+1), x^i / (i.factorial : ℝ)
theorem pol_cont (n : ℕ) : Continuous (pol n) := by unfold pol;fun_prop
theorem pol_pos {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ pol n x := by
  unfold pol;exact Finset.sum_nonneg (fun i _ => by positivity)

theorem step (n : ℕ) (x : ℝ) :
    pol (n+1) (-x) = 1-(∫ t in (0:ℝ)..x, pol n (-t)) := by
  unfold pol
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
      exact (show Continuous (fun t : ℝ => (-t)^i / (i.factorial : ℝ)) by fun_prop).intervalIntegrable _ _),
    Finset.sum_range_succ']
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [add_comm,sub_eq_add_neg,←Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_neg (fun t : ℝ => t^i),
    neg_zero,integral_pow,zero_pow (by omega : i+1 ≠ 0),Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_eq_mul_inv, mul_inv_rev]
  ring

theorem even (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ pol (2*n) (-x) := by
  induction n generalizing x with
  | zero => simpa [pol] using (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  | succ n ih =>
    have he (u : ℝ) : exp (-u) = 1-(∫ t in (0:ℝ)..u, exp (-t)) := by
      rw [intervalIntegral.integral_comp_neg exp,integral_exp,neg_zero,exp_zero];ring
    have hs (u : ℝ) (p : 0 ≤ u) : pol (2*n+1) (-u) ≤ exp (-u) := by
      rw [step,he]
      apply sub_le_sub_left
      apply intervalIntegral.integral_mono_on p
        (by exact (show Continuous (fun t : ℝ => exp (-t)) by fun_prop).intervalIntegrable _ _)
        (((pol_cont _).comp continuous_neg).intervalIntegrable _ _)
      exact fun t ht => ih ht.1
    rw [show 2*(n+1)=2*n+1+1 by omega,step,he x]
    apply sub_le_sub_left
    apply intervalIntegral.integral_mono_on hx
      (((pol_cont _).comp continuous_neg).intervalIntegrable _ _)
      (by exact (show Continuous (fun t : ℝ => exp (-t)) by fun_prop).intervalIntegrable _ _)
    exact fun t ht => hs t ht.1

def unit (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, f t

theorem u_linear {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    unit (fun t => a*f t+b*g t)=a*unit f+b*unit g := by
  unfold unit
  change (∫ t in (0:ℝ)..1, a*f t + b*g t) = _
  rw [intervalIntegral.integral_add ((hf.intervalIntegrable _ _).const_mul a)
    ((hg.intervalIntegrable _ _).const_mul b),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem u_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ g t) : unit f ≤ unit g :=
  intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) h

def moment {K : Type} [Field K] (n j : ℕ) (x : K) :=
  ∑ i ∈ Finset.range (n+1), x^i / (i.factorial : K) / (↑i+↑j+1)

theorem unit_moment (n j : ℕ) (x : ℝ) :
    unit (fun t => t^j*pol n (x*t)) = moment n j x := by
  unfold unit pol moment
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    have h (t : ℝ) : t^j*((x*t)^i/↑i.factorial)=x^i/↑i.factorial*t^(i+j) := by
      rw [mul_pow,pow_add];ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul,integral_pow,Nat.cast_add,
      one_pow,zero_pow (by omega : i+j+1 ≠ 0)]
    ring
  intro i _
  exact (show Continuous (fun t : ℝ => t^j*((x*t)^i/↑i.factorial)) by fun_prop).intervalIntegrable _ _

#print axioms even
#print axioms unit_moment
end AppendixE.Fit.Gauge
