import MResponseIntegral

noncomputable section
namespace MainPaper.Response
open Set MeasureTheory MainPaper.Carry MainPaper.Strict Function Filter Topology AppendixA AppendixF
set_option maxHeartbeats 1400000

theorem kernel_cont (μ : Measure ℝ) (y : ℝ) :
    Continuous (fun s => K μ s y) := by
  unfold K phi
  fun_prop

theorem kernel_int (ν : Measure ℝ) (y : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun s => K ν s y) μ := by
  refine ((Mix.q_int μ y).sub ((AppendixD.Bayes.lk_int measurable_id y).const_mul
    (Mix.g ν y))).congr ?_
  refine ae_of_all _ fun s ↦ ?_
  simp only [Pi.sub_apply, AppendixD.Bayes.lk, id_eq,K]
  ring

variable {ι : Type} [Fintype ι] {T : ℝ → ℝ} {u z : ι → ℝ} {ε : ℝ}

instance law_finite (T : ℝ → ℝ) (u z : ι → ℝ) (ε : ℝ) : IsFiniteMeasure (law T u z ε) := by
  unfold law
  infer_instance

theorem nonzero (hm : Measurable T) (u z : ι → ℝ) (ε : ℝ) : law T u z ε ≠ 0 :=
  law_ne (moved_meas hm u z ε)

theorem residual_sum (hm : Measurable T) (hi : Injective u) (h : Apart u z ε)
    (hw : ∀ i, window (u i) (z i) ε ⊆ U) (y : ℝ) :
    Mix.p (law T u z ε) y * (Mix.g (law T u z ε) y - Mix.g (R.map T) y) =
      ∑ i, increment T (fun s => K (R.map T) s y) (u i) (z i) ε := by
  rw [← law_diff hm hi h hw (kernel_cont _ _).measurable (kernel_int _ _)]
  unfold K
  rw [Mix.kernel_integral,Mix.kernel_integral,← Mix.g_mul (law_ne hm),
    ← Mix.g_mul (nonzero hm u z ε)]
  ring

#print axioms residual_sum
end MainPaper.Response
