import ESeriesWave
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Fourier inversion and a global bound with the exact Gaussian
absolute moment of the same order. -/
noncomputable section
namespace AppendixE.Series
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

open Complex (I)

theorem gaussian (x : ℝ) :
    (∫ t, (phi t:ℂ)*Complex.exp (-pole t*(x:ℂ))) = ↑(exp (-x^2/2)) := by
  let b : ℂ := -(1/2)
  have hb : b.re < 0 := by norm_num [b]
  have he (t : ℝ) :
      (phi t:ℂ)*Complex.exp (-pole t*x) =
      Complex.exp (b*(t:ℂ)^2 + (I*x)*t + 0) / ↑(√(2*π)) := by
    unfold phi b pole
    rw [Complex.ofReal_div,Complex.ofReal_exp,div_mul_eq_mul_div,←Complex.exp_add]
    push_cast
    ring_nf
  have h₀ : (π / -b : ℂ) ^ (1 / 2:ℂ) = ↑(√(2*π)) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    push_cast
    unfold b
    ring_nf
  have h₂ : (0:ℂ)-(I*x)^2/(4*b) = ↑(-x^2/2:ℝ) := by
    unfold b
    rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  simp_rw [he]
  rw [integral_div,integral_cexp_quadratic hb,h₀,h₂,Complex.ofReal_exp]
  field_simp

theorem integral_freq (n : ℕ) (x : ℝ) : (∫ t, freq n x t) = (ψ n x:ℂ) := by
  induction n generalizing x with
  | zero =>
    simp only [freq,pow_zero,mul_one,Complex.ofReal_mul,mul_assoc]
    rw [integral_const_mul,gaussian]
    simp [ψ,H,phi]
    ring
  | succ n ih =>
    have h := integral_dfreq n x
    simp_rw [ih] at h
    have he := h.unique (dpsi n x).ofReal_comp
    rw [Complex.ofReal_neg] at he
    exact neg_injective he

theorem psi_bound (n : ℕ) (x : ℝ) : |ψ n x| ≤ phi 0 * μ n := by
  have h := norm_integral_le_integral_norm (μ:=volume) (freq n x)
  simp_rw [integral_freq, Complex.norm_real, Real.norm_eq_abs,freq_norm,integral_const_mul] at h
  exact h

#print axioms integral_freq
#print axioms psi_bound
end AppendixE.Series
