import ESeriesHeatResidual
import ESeriesHeatSec

/-! The residual moments are the secant coefficients with exactly the
geometric series of the Laplace transform removed. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

theorem rem_even (i : ℕ) : remCoeff (2*i) = secCoeff i-4^(i+1) := by
  have he (t : ℝ) : t^(2*i) * residual t =
      t^(2*i)*Space.K t - |t|^(2*i)*lap (1/2) t := by
    rw [residual,mul_sub,pow_mul (|t|),sq_abs,←pow_mul]
  unfold remCoeff
  simp_rw [he]
  rw [integral_sub (K_int _) (absInt (by norm_num) _),absMoment (by norm_num),sub_div]
  have h₁ : secCoeff i=(∫ t : ℝ, t^(2*i)*Space.K t)/((2*i).factorial:ℝ) := by
    simp [secCoeff,M,integrand]
  rw [h₁]
  congr 1
  rw [show (1:ℝ)/(1/2)=2 by norm_num,pow_succ (2:ℝ),pow_mul,pow_succ (4:ℝ)]
  norm_num
  field_simp
  ring

theorem rem_odd (i : ℕ) : remCoeff (2*i+1) = 0 := by
  let f := fun t : ℝ => t^(2*i+1)*residual t
  have he (t : ℝ) : f (-t)= -f t := by
    simp only [f,residual,Space.K_neg,lap,abs_neg,pow_succ,pow_mul]
    ring
  have ht := integral_neg_eq_self f volume
  simp_rw [he,integral_neg] at ht
  have h₀ : (∫ t, f t) =0 := by linarith only [ht]
  exact (congrArg (fun t : ℝ => t/((2*i+1).factorial:ℝ)) h₀).trans (zero_div _)

def correction (D x : ℝ) (n depth : ℕ) := phi x *
  ∑ i ∈ Finset.range depth, (secCoeff i-4^(i+1))*H (2*i+n) x/D^(2*i)

theorem correction_eq (D x : ℝ) (n depth : ℕ) :
    approx D x n (2*depth)=correction D x n depth := by
  let f := fun j : ℕ => (-1:ℝ)^j*remCoeff j*ψ (n+j) x/D^j
  have hh (j : ℕ) : f (2*j+1)=0 := by simp only [f,rem_odd,mul_zero,zero_mul,zero_div]
  change (∑ i ∈ Finset.range (2*depth), f i) = _
  rw [even_sum depth f hh,correction,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show f (2*i)=(-1:ℝ)^(2*i)*remCoeff (2*i)*ψ (n+2*i) x/D^(2*i) from rfl,
    rem_even,ψ,add_comm n (2*i),pow_mul (-1:ℝ),neg_sq,one_pow,one_pow]
  ring

#print axioms correction_eq
end AppendixE.Series.Thermal
