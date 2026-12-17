import MCarryQuantile
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The derivative of the inverse state rank for Theorem 3.3. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory MainPaper.Carry MainPaper.Scalar Set Filter Topology

variable {G : Measure ℝ} [IsProbabilityMeasure G] {γ : ℝ → ℝ}

theorem rank_deriv (hc : Continuous γ) (hp : ∀ x, 0 < γ x)
    (he : G = volume.withDensity (fun x => ENNReal.ofReal (γ x))) (x : ℝ) :
    HasDerivAt (rank G) (γ x) x := by
  have hi {a b : ℝ} (hab : a ≤ b) : rank G b - rank G a = ∫ t in a..b, γ t := by
    rw [rank_apply,rank_apply,← measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic,
      Iic_sdiff_Iic, intervalIntegral.integral_of_le hab,Measure.real,he,
      withDensity_apply _ measurableSet_Ioc]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => (hp t).le)
      hc.measurable.aestronglyMeasurable).symm
  have h : rank G = fun y => (∫ t in x..y, γ t) + rank G x := by
    funext y
    rcases le_total x y with h|h
    · rw [← hi h,sub_add_cancel]
    rw [intervalIntegral.integral_symm,← hi h]
    ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

theorem quantile_deriv (q : Quantile G) (hc : Continuous γ) (hp : ∀ x, 0 < γ x)
    (he : G = volume.withDensity (fun x => ENNReal.ofReal (γ x))) {u : ℝ} (hu : u ∈ U) :
    HasDerivAt q.Q (γ (q.Q u))⁻¹ u := by
  have hn : U ∈ 𝓝 u := Ioo_mem_nhds hu.1 hu.2
  apply (rank_deriv hc hp he _).of_local_left_inverse (q.cont.continuousAt hn) (hp _).ne'
  filter_upwards [hn] with x hx
  exact q.right x hx

theorem quantile_regular (q : Quantile G) (hc : Continuous γ) (hp : ∀ x, 0 < γ x)
    (he : G = volume.withDensity (fun x => ENNReal.ofReal (γ x))) :
    ContinuousOn (deriv q.Q) U ∧
    ∀ u ∈ U, DifferentiableAt ℝ q.Q u ∧ 0 < deriv q.Q u := by
  constructor
  · have h := (hc.comp_continuousOn q.cont).inv₀ (fun u _ => (hp _).ne')
    exact h.congr fun _ hu => (quantile_deriv q hc hp he hu).deriv
  intro u hu
  have h := quantile_deriv q hc hp he hu
  exact ⟨h.differentiableAt,h.deriv.symm ▸ inv_pos.mpr (hp _)⟩

#print axioms rank_deriv
#print axioms quantile_deriv
#print axioms quantile_regular
end MainPaper.Strict
