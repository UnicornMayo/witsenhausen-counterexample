import MOrderedPool

/-! The restriction statement of Theorem 5.1. Restriction retains the original
mass, so the two costs are compared without any conditional normalization. -/

noncomputable section
namespace MainPaper.Scalar
open MeasureTheory AppendixA AppendixF MainPaper.Ordered

/-- A smaller action measure can use the original estimator before refitting. -/
theorem gaRisk_mono {μ ν : Measure ℝ} [IsFiniteMeasure ν] (h : μ ≤ ν)
    (h2 : Integrable (fun s => s^2) ν) : GaRisk μ ≤ GaRisk ν := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ν h
  by_cases hm : μ = 0
  · rw [hm, GaRisk, integral_zero_measure, GaRisk]
    exact integral_nonneg (risk_nonneg _)
  have hn : ν ≠ 0 := fun he => hm (le_antisymm (he ▸ h) bot_le)
  have hgain : 0 ≤ Mix.gain ν μ := by
    rw [Mix.refit hn hm (h2.mono_measure h)]
    exact integral_nonneg fun y =>
      div_nonneg (mul_nonneg (Mix.p_pos hn y).le (sq_nonneg _)) (Mix.ratio_pos hn hm y).le
  calc
    GaRisk μ ≤ ∫ s, risk (Mix.g ν) s ∂μ := sub_nonneg.mp hgain
    _ ≤ GaRisk ν := integral_mono_measure h
      (Filter.Eventually.of_forall (risk_nonneg _))
      (Mix.joint_risk (Mix.estimator hn) h2).risk_int

/-- The cost of a fixed sender with a receiver fitted to its action law. -/
def fittedCost (a : ℝ) (G : Measure ℝ) (S : ℝ → ℝ) : ℝ :=
  a * (∫ x, (S x - x)^2 ∂G) + GaRisk (G.map S)

variable {a : ℝ} {G G' : Measure ℝ} [IsFiniteMeasure G] {S : ℝ → ℝ}

theorem fittedCost_mono (h : G' ≤ G) (ha : 0 ≤ a) (hS : Measurable S)
    (hctrl : Integrable (fun x => (S x - x)^2) G)
    (h2 : Integrable (fun x => (S x)^2) G) :
    fittedCost a G' S ≤ fittedCost a G S := by
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (integral_mono_measure h (Filter.Eventually.of_forall fun _ => sq_nonneg _) hctrl) ha
  · apply gaRisk_mono (Measure.map_mono h hS)
    exact (integrable_map_measure (by fun_prop) hS.aemeasurable).mpr h2

theorem fittedCost_restrict (ha : 0 ≤ a) (hS : Measurable S)
    (hctrl : Integrable (fun x => (S x - x)^2) G)
    (h2 : Integrable (fun x => (S x)^2) G) (I : Set ℝ) :
    fittedCost a (G.restrict I) S ≤ fittedCost a G S :=
  fittedCost_mono Measure.restrict_le_self ha hS hctrl h2

/-- When the fitted policy attains the minimum, restricting it to any interval
and refitting gives the comparison with zero error budget. -/
theorem minimizer_restrict {Jstar : ℝ} (ha : 0 ≤ a) (hS : Measurable S)
    (hctrl : Integrable (fun x => (S x - x)^2) G)
    (hX : Integrable (fun x => x^2) G) (hmin : fittedCost a G S = Jstar) (I : Set ℝ) :
    fittedCost a (G.restrict I) S ≤ Jstar + 0 := by
  have h2 : Integrable (fun x => (S x)^2) G := by
    apply ((hctrl.add hX).const_mul 2).mono_nonneg (by fun_prop)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    refine Filter.Eventually.of_forall fun x => ?_
    change (S x)^2 ≤ 2 * ((S x - x)^2 + x^2)
    linarith only [sq_nonneg (S x - 2 * x)]
  rw [add_zero, ← hmin]
  exact fittedCost_restrict ha hS hctrl h2 I

#print axioms gaRisk_mono
#print axioms fittedCost_mono
#print axioms fittedCost_restrict
#print axioms minimizer_restrict
end MainPaper.Scalar
