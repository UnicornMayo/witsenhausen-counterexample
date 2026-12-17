import MStrictQuantile
import MCarrySlice
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform relative quadratic bounds on the quantile area. The change of
variables r = u + z t puts either orientation on the same unit interval.
The second factor of z enters when differentiating in t. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory MainPaper.Carry Set Filter Topology
set_option maxHeartbeats 1200000

/-- Uniform relative bounds use positivity only on the compact set. -/
theorem uniform_relative {D : ℝ → ℝ} (hc : ContinuousOn D U)
    {I : Set ℝ} (hI : IsCompact I) (hi : I ⊆ U) (hp : ∀ u ∈ I, 0 < D u)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ I, ∀ z : ℝ, |z| ≤ δ →
      u + z ∈ U ∧ (1-η)*D u ≤ D (u+z) ∧ D (u+z) ≤ (1+η)*D u := by
  let A := {p : ℝ × ℝ | p.1 + p.2 ∈ U ∧ (1-η)*D p.1 ≤ D (p.1+p.2) ∧
    D (p.1+p.2) ≤ (1+η)*D p.1}
  have hn : I ×ˢ {(0 : ℝ)} ⊆ interior A := by
    rintro ⟨u,z⟩ ⟨hu,hz⟩
    change z = 0 at hz
    subst z
    have hu' := hi hu
    have hU : U ∈ 𝓝 u := Ioo_mem_nhds hu'.1 hu'.2
    have h₀ : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (u,0)) (𝓝 u) :=
      continuous_fst.tendsto _
    have h₁ : Tendsto (fun p : ℝ × ℝ => p.1+p.2) (𝓝 (u,0)) (𝓝 u) := by
      simpa only [Pi.add_apply,add_zero] using! (continuous_fst.add continuous_snd).tendsto (u,(0 : ℝ))
    have hD := (hc.continuousAt hU).tendsto
    have hl := (tendsto_const_nhds (x := 1-η) |>.mul (hD.comp h₀)).eventually_lt
      (hD.comp h₁) (by nlinarith [mul_pos hη (hp u hu)])
    have hr := (hD.comp h₁).eventually_lt
      (tendsto_const_nhds (x := 1+η) |>.mul (hD.comp h₀)) (by nlinarith [mul_pos hη (hp u hu)])
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h₁ hU,hl,hr] with p h1 h2 h3
    exact ⟨h1,h2.le,h3.le⟩
  obtain ⟨B,C,_,ho,hB,hC,hBC⟩ := generalized_tube_lemma hI isCompact_singleton isOpen_interior hn
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hC (mem_singleton _)))
  refine ⟨ε/2,half_pos hε,fun u hu z hz => ?_⟩
  have hz' : z ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hz.trans_lt (half_lt_self hε)
  exact (show (u,z) ∈ A from interior_subset (hBC (show (u,z) ∈ B ×ˢ C from ⟨hB hu,hball hz'⟩)))

theorem area_segment (Q : ℝ → ℝ) (u z : ℝ) :
    area Q (u+z) u = ∫ t in (0 : ℝ)..1, z*(Q (u+z*t) - Q u) := by
  rw [intervalIntegral.integral_const_mul]
  have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun r => Q r - Q u) z u
  simpa only [smul_eq_mul,mul_zero,mul_one,zero_add,add_comm z u,add_comm (z*_) u,area]
    using h.symm

private theorem integral_bounds {F : ℝ → ℝ} {a b : ℝ} (hzero : F 0 = 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F t ∧ a ≤ deriv F t ∧ deriv F t ≤ b) :
    a ≤ 2 * (∫ t in (0 : ℝ)..1, F t) ∧ 2 * (∫ t in (0 : ℝ)..1, F t) ≤ b := by
  have hc : ContinuousOn F (Icc (0 : ℝ) 1) :=
    fun t ht => (hd t ht).1.continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ F (interior (Icc (0 : ℝ) 1)) :=
    fun t ht => (hd t (interior_subset ht)).1.differentiableWithinAt
  have hint : IntervalIntegrable F volume 0 1 := hc.intervalIntegrable_of_Icc zero_le_one
  have hlin (c : ℝ) : IntervalIntegrable (fun t => c*t) volume 0 1 :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have hl : (∫ t in (0 : ℝ)..1, a*t) ≤ ∫ t in (0 : ℝ)..1, F t := by
    apply intervalIntegral.integral_mono_on zero_le_one (hlin a) hint
    intro t ht
    simpa only [hzero,sub_zero] using
      (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv hc hf
        (fun t ht => (hd t (interior_subset ht)).2.1)
        0 (left_mem_Icc.mpr zero_le_one) t ht ht.1
  have hh : (∫ t in (0 : ℝ)..1, F t) ≤ ∫ t in (0 : ℝ)..1, b*t := by
    apply intervalIntegral.integral_mono_on zero_le_one hint (hlin b)
    intro t ht
    simpa only [hzero,sub_zero] using
      (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le hc hf
        (fun t ht => (hd t (interior_subset ht)).2.2)
        0 (left_mem_Icc.mpr zero_le_one) t ht ht.1
  rw [intervalIntegral.integral_const_mul,integral_id] at hl hh
  constructor <;> linarith

/-- Two-sided comparison on a compact rank set. This form allows the
uniform error to be integrated against the Stieltjes measure, including
at jump atoms. -/
theorem area_uniform {Q : ℝ → ℝ} (hc : ContinuousOn (deriv Q) U)
    (hd : ∀ u ∈ U, DifferentiableAt ℝ Q u ∧ 0 < deriv Q u)
    {I : Set ℝ} (hI : IsCompact I) (hi : I ⊆ U) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ I, ∀ z : ℝ, |z| ≤ δ →
      (1-η)*deriv Q u*z^2 ≤ 2*area Q (u+z) u ∧
      2*area Q (u+z) u ≤ (1+η)*deriv Q u*z^2 := by
  obtain ⟨δ,hδ,hrel⟩ := uniform_relative hc hI hi (fun u hu => (hd u (hi hu)).2) hη
  refine ⟨δ,hδ,fun u hu z hz => ?_⟩
  rw [area_segment]
  apply integral_bounds (by simp)
  intro t ht
  have hzt : |z*t| ≤ δ := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans hz
  obtain ⟨htU,hl,hh⟩ := hrel u hu (z*t) hzt
  have ha : HasDerivAt (fun t => u+z*t) z t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul z).const_add u)
  have hf : HasDerivAt (fun t => z*(Q (u+z*t) - Q u)) (deriv Q (u+z*t)*z^2) t :=
    ((((hd _ htU).1.hasDerivAt.comp t ha).sub_const (Q u)).const_mul z).congr_deriv (by ring)
  rw [hf.deriv]
  exact ⟨hf.differentiableAt,mul_le_mul_of_nonneg_right hl (sq_nonneg z),
    mul_le_mul_of_nonneg_right hh (sq_nonneg z)⟩

#print axioms area_uniform
#print axioms uniform_relative
#print axioms area_segment
end MainPaper.Strict
