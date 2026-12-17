import MRegretResult
import MResponseCrossBase

noncomputable section
namespace MainPaper.Benchmark
open MeasureTheory AppendixA AppendixABCD AppendixD AppendixD.Force
set_option maxHeartbeats 1800000

/-- A randomized sender under the benchmark state marginal is bounded by
the same optimal value. Only the classical attainment premise is external. -/
theorem joint_lower {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (hx : P.map Prod.fst = Bayes.source) {g : ℝ → ℝ} (hg : Measurable g)
    (hex : ∃ S k : ℝ → ℝ, Measurable S ∧ Measurable k ∧ Minimizes S k) :
    ENNReal.ofReal 0.1669091 ≤ jointJ P g := by
  rcases lt_or_eq_of_le (le_top : jointJ P g ≤ ⊤) with hf|he
  · have : IsProbabilityMeasure (P.map Prod.snd) :=
      Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
    have hE : Estimator (jointReceiver P) := (Bayes.fitted (P.map Prod.snd) measurable_id).regular
    have hr := (Cross.joint_refit P hg hf).1
    have hc : Continuous (risk (jointReceiver P)) :=
      continuous_iff_continuousAt.mpr fun s => (hE.risk_diff s).continuousAt
    obtain ⟨V,hV⟩ := Response.best_exists (a := 1/25) (by norm_num) (risk_nonneg _) hc
    have hs : ∀ x, Minimum (jointReceiver P) x (V x) := hV
    obtain ⟨hm,hc',_⟩ := Cross.response_cost hx hE (hr.trans_lt hf) hs
    exact (AppendixABCDE.all_policies hex hm hE.measurable).trans (hc'.trans hr)
  rw [he]
  exact le_top

/-- The relative-error calculation takes the feasible cost as a premise. -/
theorem relative_cost {S k A g : ℝ → ℝ} (hS : Measurable S) (hk : Measurable k)
    (ho : Minimizes S k) (hA : Measurable A) (hg : Measurable g)
    (hu : J A g < ENNReal.ofReal 0.166922310095540648) :
    0.1669091 ≤ (J S k).toReal ∧ (J S k).toReal ≤ (J A g).toReal ∧
    (J A g).toReal < (1 + 0.01/100) * (J S k).toReal := by
  have h₁ := ho A g hA hg
  have ht := hu.trans ENNReal.ofReal_lt_top
  have h₂ := ENNReal.toReal_mono (h₁.trans_lt ht).ne (AppendixABCDE.minimizer_lower hS hk ho)
  have h₃ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu.le
  rw [ENNReal.toReal_ofReal (by norm_num)] at h₂ h₃
  exact ⟨h₂, ENNReal.toReal_mono ht.ne h₁, by linarith only [h₂,h₃]⟩

#print axioms joint_lower
#print axioms relative_cost
end MainPaper.Benchmark
