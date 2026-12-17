import DRefit
import DSlopeComplete

/-! Finite action measures for the Gaussian channel. The densities
and posterior means are taken on action space itself. -/
noncomputable section
namespace AppendixF.Mix
open MeasureTheory AppendixA AppendixD AppendixD.Bayes Set Real
set_option maxHeartbeats 2000000

def p (μ : Measure ℝ) (y : ℝ) := den μ id y
def q (μ : Measure ℝ) (y : ℝ) := ∫ s, phi (y-s)*s ∂μ
def g (μ : Measure ℝ) (y : ℝ) := q μ y / p μ y
def u (μ ν : Measure ℝ) (y : ℝ) := p ν y / p μ y - 1
def gain (μ ν : Measure ℝ) :=
  (∫ s, risk (g μ) s ∂ν) - ∫ s, risk (g ν) s ∂ν

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] in
theorem mass (hm : μ ≠ 0) : 0 < μ univ := Measure.measure_univ_pos.mpr hm

theorem p_pos (hm : μ ≠ 0) (y : ℝ) : 0 < p μ y :=
  Overlap.pos (mass hm) measurable_id y

theorem q_int (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    Integrable (fun s => phi (y-s)*s) μ := by
  simpa only [lk,id_eq,mul_comm] using Overlap.first_int (μ:=μ) measurable_id y

theorem g_eq (μ : Measure ℝ) : g μ = Overlap.mean μ id := by
  funext y
  simp only [g,q,p,Overlap.mean,lk,id_eq,mul_comm]

theorem g_mul (hm : μ ≠ 0) (y : ℝ) : g μ y * p μ y = q μ y :=
  div_mul_cancel₀ _ (p_pos hm y).ne'

theorem p_deriv (hm : μ ≠ 0) (y : ℝ) :
    HasDerivAt (p μ) ((g μ y-y)*p μ y) y := by
  rw [g_eq]
  exact Overlap.score (mass hm) measurable_id y

theorem ratio_pos (hm : μ ≠ 0) (hn : ν ≠ 0) (y : ℝ) : 0 < 1+u μ ν y := by
  rw [u,add_sub_cancel]
  exact div_pos (p_pos hn y) (p_pos hm y)

theorem ratio_deriv (hm : μ ≠ 0) (hn : ν ≠ 0) (y : ℝ) :
    HasDerivAt (u μ ν) ((g ν y-g μ y)*(1+u μ ν y)) y := by
  have hp := (p_pos hm y).ne'
  apply (((p_deriv hn y).div (p_deriv hm y) hp).sub_const 1).congr_deriv
  unfold u
  field_simp
  ring

theorem log_deriv (hm : μ ≠ 0) (hn : ν ≠ 0) (y : ℝ) :
    HasDerivAt (fun t => log (1+u μ ν t)) (g ν y-g μ y) y := by
  have hp := (ratio_pos hm hn y).ne'
  exact (((ratio_deriv hm hn y).const_add 1).log hp).congr_deriv (mul_div_cancel_right₀ _ hp)

#print axioms log_deriv
end AppendixF.Mix
