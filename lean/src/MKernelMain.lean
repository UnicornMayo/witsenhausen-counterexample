import MKernelDerivative
import MKernelHermite
import MKernelPosterior

/-! Proposition 2.2. Differentiating fixed observation kernels avoids
differentiating the conditional measure. -/
noncomputable section
namespace MainPaper.Kernel
open MeasureTheory AppendixA AppendixD.Bayes AppendixF AppendixE.Series
set_option maxHeartbeats 1600000

theorem hermite_shift (j : ℕ) (z : ℝ) :
    (j:ℝ) * ψ (j-1) z = deriv (H j) z * phi z := by
  cases j with
  | zero => simp [dH_zero]
  | succ j => simpa using (correction_formula j z).symm

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hp : μ ≠ 0)
include hp

theorem raw_eq (j : ℕ) (s z : ℝ) :
    raw μ j s (s+z) = z * deriv (H j) z * phi z + post μ j s (s+z) * phi z := by
  rw [raw,post_formula hp,add_sub_cancel_left,
    mul_left_comm (j:ℝ) (B μ (s+z)) (ψ (j-1) z),hermite_shift,ψ,B]
  ring

theorem post_int (j : ℕ) (s : ℝ) : Integrable (fun z => post μ j s (s+z) * phi z) := by
  apply (((raw_int hp j s).comp_add_left s).sub (correction_int j)).congr
  filter_upwards with z
  change raw μ j s (s+z) - z * deriv (H j) z * phi z = _
  rw [raw_eq hp, add_sub_cancel_left]

theorem signed_kernel (j : ℕ) (s : ℝ) :
    iteratedDeriv j (risk (Mix.g μ)) s =
      (if j = 2 then (2 : ℝ) else 0) + ∫ z, post μ j s (s+z) * phi z := by
  rw [all_derivatives hp,term_eq hp,← integral_add_left_eq_self (raw μ j s) s,
    ← correction j,←integral_add (correction_int j) (post_int hp j s)]
  exact integral_congr_ae (ae_of_all _ (raw_eq hp j s))

theorem posterior_derivatives (j : ℕ) (s : ℝ) :
    iteratedDeriv j (risk (Mix.g μ)) s =
      (if j = 2 then (2 : ℝ) else 0) +
      ∫ z, (∫ w, L j (w-s) z ∂posterior ((μ Set.univ)⁻¹ • μ) id (s+z)) * phi z := by
  rw [signed_kernel hp]
  simp_rw [post_integral hp,add_sub_cancel_left]
#print axioms signed_kernel
#print axioms posterior_derivatives
end MainPaper.Kernel
