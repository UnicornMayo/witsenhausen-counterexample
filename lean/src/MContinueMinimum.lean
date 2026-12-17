import MContinueRisk
import MContinueDual

/-! The terminal minimum over every measurable estimator. The only finite
quantity assumed of a competitor is its budget. -/
noncomputable section
namespace MainPaper.Continue
open MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem end_min_extended (hp : μ ≠ 0) (h₂ : Integrable (fun x => x^2) μ)
    (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsLeast {v : ENNReal | ∃ f : ℝ → ℝ, Measurable f ∧ budget μ f ≤ ENNReal.ofReal r ∧
      v = e f t} (ENNReal.ofReal (bEnd μ t r)) := by
  have hmin := (end_min hp h₂ t hr).1
  have hbudget (f : ℝ → ℝ) (hi : Integrable (excess μ f)) :
      budget μ f = ENNReal.ofReal (∫ y, excess μ f y) := by
    rw [budget, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (excess_pos μ f))]
  constructor
  · obtain ⟨f,hf,hi,hb,he⟩ := hmin.1
    refine ⟨f,hf,?_,?_⟩
    · rw [hbudget f (hi false)]
      exact ENNReal.ofReal_le_ofReal hb
    · have h₁ : Integrable (one f t) := hi true
      rw [e_real h₁, ← one_integral]
      exact congrArg ENNReal.ofReal he
  · rintro _ ⟨f,hf,hb,rfl⟩
    by_cases ht : e f t = ⊤
    · rw [ht]
      exact le_top
    have h₀ : Integrable (excess μ f) :=
      ⟨(excess_meas μ hf).aestronglyMeasurable,
       (hasFiniteIntegral_iff_ofReal (ae_of_all _ (excess_pos μ f))).mpr
         (hb.trans_lt ENNReal.ofReal_lt_top)⟩
    have h₁ := one_int hf ht
    rw [hbudget f h₀, ENNReal.ofReal_le_ofReal_iff hr] at hb
    rw [e_real h₁, ← one_integral]
    apply ENNReal.ofReal_le_ofReal
    apply hmin.2
    refine ⟨f,hf,?_,hb,rfl⟩
    rintro (_|_)
    · exact h₀
    exact h₁

#print axioms end_min_extended
end MainPaper.Continue
