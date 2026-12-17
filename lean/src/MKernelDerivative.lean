import MKernelZero
import MKernelConvolution

noncomputable section
namespace MainPaper.Kernel
open MeasureTheory AppendixA AppendixF AppendixE.Series
set_option maxHeartbeats 1600000

def conv (f : ℝ → ℝ) (j : ℕ) (s : ℝ) := ∫ y, f y * ψ j (y-s)

def term (μ : Measure ℝ) (j : ℕ) (s : ℝ) :=
  conv (A μ) j s - s * conv (B μ) j s - (j:ℝ) * conv (B μ) (j-1) s

def raw (μ : Measure ℝ) (j : ℕ) (s y : ℝ) :=
  A μ y * ψ j (y-s) - s * (B μ y * ψ j (y-s)) - (j:ℝ) * (B μ y * ψ (j-1) (y-s))

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hp : μ ≠ 0)
include hp

theorem raw_int (j : ℕ) (s : ℝ) : Integrable (raw μ j s) := by
  exact ((conv_int (A_meas μ) (A_growth hp) j s).sub
    ((conv_int (B_meas μ) (B_growth hp) j s).const_mul s)).sub
      ((conv_int (B_meas μ) (B_growth hp) (j-1) s).const_mul (j:ℝ))

theorem term_eq (j : ℕ) (s : ℝ) : term μ j s = ∫ y, raw μ j s y := by
  have hi := conv_int (A_meas μ) (A_growth hp) j s
  have hk := conv_int (B_meas μ) (B_growth hp)
  unfold term raw conv
  have hi₁ : Integrable (fun y => A μ y * ψ j (y-s) - s * (B μ y * ψ j (y-s))) := hi.sub ((hk j s).const_mul s)
  rw [integral_sub hi₁ ((hk (j-1) s).const_mul (j:ℝ)),
    integral_sub hi ((hk j s).const_mul s), integral_const_mul, integral_const_mul]

theorem term_step (j : ℕ) (s : ℝ) : HasDerivAt (term μ j) (term μ (j+1) s) s := by
  have hd (k : ℕ) : HasDerivAt (conv (B μ) k) (conv (B μ) (k+1) s) s :=
    conv_deriv (B_meas μ) (B_growth hp) k s
  have ha : HasDerivAt (conv (A μ) j) (conv (A μ) (j+1) s) s :=
    conv_deriv (A_meas μ) (A_growth hp) j s
  refine ((ha.sub ((hasDerivAt_id' s).fun_mul (hd j))).sub
    ((hd (j-1)).const_mul (j:ℝ))).congr_deriv ?_
  cases j <;> simp [term] <;> ring

theorem all_derivatives (j : ℕ) : iteratedDeriv j (risk (Mix.g μ)) = term μ j := by
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    funext s
    rw [term_eq hp,risk_zero hp]
    apply integral_congr_ae
    filter_upwards with y
    unfold raw
    push_cast
    ring
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun s => (term_step hp j s).deriv
#print axioms all_derivatives
end MainPaper.Kernel
