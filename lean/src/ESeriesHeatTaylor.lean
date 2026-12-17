import ESeriesHeatLaplace
import Mathlib.Analysis.Calculus.Taylor

/-! Uniform Hermite Taylor bound at arbitrary order. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

theorem iter (n j : ℕ) (x : ℝ) :
    iteratedDeriv j (ψ n) x = (-1:ℝ)^j * ψ (n+j) x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,funext ih,((dpsi (n+j) x).const_mul ((-1:ℝ)^j)).deriv]
    rw [pow_succ,←Nat.add_assoc]
    ring

theorem smooth (n j : ℕ) : ContDiff ℝ j (ψ n) := by
  have hh : ContDiff ℝ (j:ℕ∞) (ψ n) := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro m _
    rw [funext (iter n m)]
    exact fun x => ((dpsi (n+m) x).const_mul _).differentiableAt
  simpa using hh

def jet (n m : ℕ) (x h : ℝ) :=
  ∑ j ∈ Finset.range m, (-h)^j * ψ (n+j) x / (j.factorial:ℝ)

theorem taylor_psi (n m : ℕ) (hm : 0 < m) (x h : ℝ) :
    |ψ n (x+h) - jet n m x h| ≤ phi 0 * μ (n+m) * |h|^m / (m.factorial:ℝ) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  subst m
  by_cases hh : x=x+h
  · have he : h=0 := by linarith only [hh]
    subst h
    rw [jet,Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [zero_pow hb]
    simp
  have hc : ContDiffOn ℝ (j+1) (ψ n) (uIcc x (x+h)) := by
    simpa using (smooth n (j+1)).contDiffOn (s:=uIcc x (x+h))
  have he : taylorWithinEval (ψ n) j (uIcc x (x+h)) x (x+h) = jet n (j+1) x h := by
    rw [taylor_within_apply,jet]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hh)
      (smooth n i).contDiffAt left_mem_uIcc,iter,smul_eq_mul,add_sub_cancel_left]
    rw [neg_eq_neg_one_mul h,mul_pow]
    ring
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=j) hh hc
  rw [←he,hz,iter,add_sub_cancel_left,abs_div,abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,
    abs_one,one_pow,one_mul,abs_of_nonneg (by positivity : 0 ≤ ((j+1).factorial:ℝ))]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (psi_bound _ _) (by positivity)) (by positivity)

#print axioms taylor_psi
end AppendixE.Series.Thermal
