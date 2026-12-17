import MRegretBase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A translated triangular test against the law of the initial state.
The cap on a sum of translates is needed only almost everywhere. -/
noncomputable section
namespace MainPaper.Cross
open MeasureTheory Set Real
set_option maxHeartbeats 1600000

def tent (b t : ℝ) := max 0 (b - |t|)

theorem tent_area {b : ℝ} (hb : 0 ≤ b) :
    Integrable (tent b) volume ∧ (∫ t, tent b t) = b^2 := by
  let L := (Ioc (-b) 0).indicator (fun t : ℝ => b+t)
  let R := (Ioc 0 b).indicator (fun t : ℝ => b-t)
  have hi : Integrable L volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (Continuous.integrableOn_Ioc (by fun_prop))
  have hj : Integrable R volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (Continuous.integrableOn_Ioc (by fun_prop))
  have he : tent b = L+R := by
    funext t
    simp only [L,R,tent,Pi.add_apply,indicator,mem_Ioc]
    rcases le_total t 0 with h|h
    · rw [abs_of_nonpos h]
      split_ifs <;> grind
    rw [abs_of_nonneg h]
    split_ifs <;> grind
  rw [he]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add' hi hj]
  unfold L R
  rw [integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr hb),← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _),
    integral_id,integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {γ : ℝ → ℝ} {b : ℝ}

structure Density (P : Measure Ω) (X : Ω → ℝ) (γ : ℝ → ℝ) : Prop where
  meas : Measurable X
  density : Measurable γ
  nonneg : ∀ x, 0 ≤ γ x
  law : P.map X = volume.withDensity (fun x => ENNReal.ofReal (γ x))

theorem Density.translate (h : Density P X γ) (hb : 0 ≤ b) (s : ℝ) :
    Integrable (fun ω => tent b (X ω - s)) P ∧
    Integrable (fun t => γ (s+t)*tent b t) volume ∧
    (∫ ω, tent b (X ω-s) ∂P) = ∫ t, γ (s+t)*tent b t := by
  let f := fun t => tent b (t-s)
  have hf : Measurable f := by unfold f tent; fun_prop
  have hi : Integrable f (P.map X) := by
    refine Integrable.of_bound hf.aestronglyMeasurable b (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f t from le_max_left _ _)]
    exact max_le hb (sub_le_self _ (abs_nonneg _))
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable h.meas.aemeasurable).mp hi,?_⟩
  have hl := integral_map h.meas.aemeasurable (hf.aestronglyMeasurable (μ:=P.map X))
  rw [h.law] at hi
  rw [h.law,integral_withDensity_eq_integral_toReal_smul h.density.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hl
  have ht := (integrable_withDensity_iff_integrable_smul' h.density.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (h.nonneg _)] at ht hl
  constructor
  · simpa only [f,add_sub_cancel_left] using ht.comp_add_left s
  have he := (integral_add_left_eq_self (μ:=volume) (fun t => γ t*f t) s).trans hl
  simpa only [f,add_sub_cancel_left] using he.symm

theorem Density.tents (h : Density P X γ) (hb : 0 ≤ b)
    {ι : Type*} [Fintype ι] (s : ι → ℝ) {D : ℝ}
    (hd : ∀ᵐ t ∂volume, ∑ i, γ (s i+t) ≤ D) :
    (∑ i, ∫ ω, tent b (X ω-s i) ∂P) ≤ D*b^2 := by
  simp_rw [(h.translate hb _).2.2]
  have hi := fun i (_ : i ∈ (Finset.univ : Finset ι)) => (h.translate hb (s i)).2.1
  rw [← integral_finsetSum _ hi,← (tent_area hb).2,← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ hi) ((tent_area hb).1.const_mul D)
  filter_upwards [hd] with t ht
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ht (le_max_left _ _)

#print axioms Density.tents
end MainPaper.Cross
