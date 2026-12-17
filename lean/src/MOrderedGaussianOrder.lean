import MOrderedBase
import FBridge
import Mathlib.MeasureTheory.Measure.Support

/-! The posterior means of two Gaussian groups inherit the order of their
action supports. The adjacent-pair condition uses only actual support
points and permits unbounded exterior groups. -/
noncomputable section
namespace MainPaper.Ordered
open MeasureTheory Set AppendixA AppendixD AppendixD.Bayes AppendixF
set_option maxHeartbeats 1800000

theorem p_cont (μ : Measure ℝ) [IsFiniteMeasure μ] : Continuous (Mix.p μ) := by
  by_cases hμ : μ = 0
  · subst μ
    rw [show Mix.p 0 = fun _ => 0 by funext y; simp [Mix.p,den]]
    exact continuous_const
  exact continuous_iff_continuousAt.mpr (fun y => (Mix.p_deriv hμ y).continuousAt)

theorem g_cont (μ : Measure ℝ) [IsFiniteMeasure μ] : Continuous (Mix.g μ) := by
  by_cases hμ : μ = 0
  · subst μ
    rw [show Mix.g 0 = fun _ => 0 by funext y; simp [Mix.g,Mix.q]]
    exact continuous_const
  have : NeZero μ := ⟨hμ⟩
  have : IsProbabilityMeasure ((μ univ)⁻¹ • μ) := isProbabilityMeasureSMul
  have he : Mix.g μ = fit ((μ univ)⁻¹ • μ) id := by
    funext y
    have hc := inv_ne_zero (ENNReal.toReal_pos (Mix.mass hμ).ne' (measure_lt_top μ univ).ne).ne'
    rw [fit,posterior_integral measurable_id]
    simp only [Mix.g,Mix.q,Mix.p,den,lk,id_eq,integral_smul_measure,smul_eq_mul,
      ENNReal.toReal_inv,mul_div_mul_left _ _ hc]
  rw [he]
  exact continuous_iff_continuousAt.mpr (fun y => (fit_score measurable_id y).continuousAt)

theorem p_meas (μ : Measure ℝ) [IsFiniteMeasure μ] : Measurable (Mix.p μ) := (p_cont μ).measurable
theorem g_meas (μ : Measure ℝ) [IsFiniteMeasure μ] : Measurable (Mix.g μ) := (g_cont μ).measurable

theorem g_order {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ ≠ 0) (hν : ν ≠ 0) (h : ∀ s ∈ μ.support, ∀ t ∈ ν.support, s ≤ t)
    (y : ℝ) : Mix.g μ y ≤ Mix.g ν y := by
  rw [Mix.g_eq,Mix.g_eq]
  refine Overlap.le_mean (Mix.mass hν) measurable_id ?_ y
  filter_upwards [Measure.support_mem_ae] with t ht
  refine Overlap.mean_le (Mix.mass hμ) measurable_id ?_ y
  filter_upwards [Measure.support_mem_ae] with s hs
  exact h s hs t ht

def OrderedSupports (μ : ℕ → Measure ℝ) (n : ℕ) :=
  ∀ i, i+1 < n → ∀ s ∈ (μ i).support, ∀ t ∈ (μ (i+1)).support, s ≤ t

theorem g_ordered {n : ℕ} {μ : ℕ → Measure ℝ}
    (hfin : ∀ i < n, IsFiniteMeasure (μ i)) (hpos : ∀ i < n, μ i ≠ 0)
    (h : OrderedSupports μ n) {i j : ℕ} (hij : i < j) (hj : j < n) (y : ℝ) :
    Mix.g (μ i) y ≤ Mix.g (μ j) y := by
  have hadj (k : ℕ) (hk : k+1 < n) : Mix.g (μ k) y ≤ Mix.g (μ (k+1)) y := by
    have := hfin k (by omega)
    have := hfin (k+1) hk
    exact g_order (hpos k (by omega)) (hpos (k+1) hk) (h k hk) y
  induction j, hij using Nat.le_induction with
  | base => exact hadj i hj
  | succ j _ ih => exact (ih (by omega)).trans (hadj j hj)

#print axioms p_cont
#print axioms g_cont
#print axioms g_ordered
end MainPaper.Ordered
