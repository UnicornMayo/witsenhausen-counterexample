import MStrictArea
import MStrictDense
import MCarryMain

noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set MainPaper.Carry AppendixF
set_option maxHeartbeats 1200000

structure Regular (Q T : ℝ → ℝ) (a : ℝ) extends RankPolicy Q T a where
  continuous : ContinuousOn (deriv Q) U
  smooth : ∀ u ∈ U, DifferentiableAt ℝ Q u ∧ 0 < deriv Q u
  optimal : ∀ D : Shift, saving T D ≤ increase Q T a D

abbrev Space (a : ℝ) (Q T : ℝ → ℝ) := Lp ℝ 2 (rankMeasure a Q T)
def energy (a : ℝ) (Q T f : ℝ → ℝ) := ∫ u, a * deriv Q u * (f u)^2 ∂dT T

theorem bounded_U : Bornology.IsBounded U :=
  (isCompact_Icc (a := (0:ℝ)) (b := 1)).isBounded.subset Ioo_subset_Icc_self

variable {a : ℝ} {Q T f : ℝ → ℝ}
theorem Test.compact (hf : Test U f) : IsCompact (tsupport f) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _, bounded_U.subset hf.2⟩

theorem Test.bound (hf : Test U f) : ∃ C : ℝ, 0 < C ∧ ∀ u, |deriv f u| ≤ C := by
  obtain ⟨C,hC⟩ := hf.compact.exists_bound_of_continuousOn
    hf.1.continuous_deriv_one.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · simpa only [Real.norm_eq_abs] using (hC x hx).trans (le_max_right 1 _)
  rw [deriv_of_notMem_tsupport hx,abs_zero]
  exact zero_le_one.trans (le_max_left _ _)

theorem Test.small (hf : Test U f) {δ : ℝ} (hd : 0 ≤ δ) (hb : ∀ u ∈ U, |deriv f u| ≤ δ)
    (u : ℝ) (hu : u ∈ U) : |f u| ≤ δ := by
  have h : ∀ x ∈ (univ : Set ℝ), ‖deriv f x‖ ≤ δ := by
    intro x _
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ U
    · exact hb x hx
    rw [deriv_of_notMem_tsupport (fun h => hx (hf.2 h)),abs_zero]
    exact hd
  have hz : f 0 = 0 := by
    exact image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl 0) (hf.2 h).1)
  have hl := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun x _ => hf.1.differentiable one_ne_zero x) h (mem_univ 0) (mem_univ u)
  rw [hz,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hu.1] at hl
  exact hl.trans (mul_le_of_le_one_right hd hu.2.le)

theorem Test.scale (hf : Test U f) (t : ℝ) : Test U (t • f) :=
  ⟨contDiff_const.mul hf.1, (tsupport_mul_subset_right (f := fun _ => t) (g := f)).trans hf.2⟩

theorem Test.scale_deriv (hf : Test U f) (t u : ℝ) :
    deriv (t • f) u = t * deriv f u :=
  ((hf.1.differentiable one_ne_zero u).hasDerivAt.const_mul t).deriv

theorem rank_ae (a : ℝ) (Q T : ℝ → ℝ) : ∀ᵐ u ∂rankMeasure a Q T, u ∈ U :=
  (withDensity_absolutelyContinuous _ _).ae_le (dT_ae T)

theorem energy_scale (a : ℝ) (Q T f : ℝ → ℝ) (t : ℝ) :
    energy a Q T (t • f) = t^2 * energy a Q T f := by
  unfold energy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

namespace Regular
variable (b : Regular Q T a)
include b

theorem finite {I : Set ℝ} (hi : IsCompact I) (hs : I ⊆ U) :
    rankMeasure a Q T I ≠ ⊤ := by
  obtain ⟨C,hC⟩ := hi.exists_bound_of_continuousOn
    (show ContinuousOn (fun u => a * deriv Q u) I from continuousOn_const.mul (b.continuous.mono hs))
  rw [rankMeasure,withDensity_apply _ hi.measurableSet]
  apply ne_of_lt
  refine lt_of_le_of_lt (b := ∫⁻ _ in I, ENNReal.ofReal C ∂dT T) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem hi.measurableSet] with u hu
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC u hu))
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr (finite_compact b.ordered b.right hi hs))

theorem mem (hf : Test U f) : MemLp f 2 (rankMeasure a Q T) := test_mem bounded_U b.finite hf

theorem weight :
    (fun u => (ENNReal.ofReal (a * deriv Q u)).toReal) =ᵐ[dT T] fun u => a * deriv Q u := by
  filter_upwards [dT_ae T] with u hu
  exact ENNReal.toReal_ofReal (mul_pos b.pos (b.smooth u hu).2).le

theorem int_energy (hf : MemLp f 2 (rankMeasure a Q T)) :
    Integrable (fun u => a * deriv Q u * (f u)^2) (dT T) := by
  have hi := hf.integrable_sq
  rw [rankMeasure,integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun u => a * deriv Q u) from measurable_const.mul (measurable_deriv Q)).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  refine hi.congr ?_
  filter_upwards [b.weight] with u hu
  exact congrArg (fun z : ℝ => z * f u ^ 2) hu

theorem energy_eq (hf : MemLp f 2 (rankMeasure a Q T)) :
    ‖hf.toLp f‖^2 = energy a Q T f := by
  rw [Budget.lp_sq,energy]
  trans ∫ u, f u ^ 2 ∂rankMeasure a Q T
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with u hu
    rw [hu]
  rw [rankMeasure,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun u => a * deriv Q u) from measurable_const.mul (measurable_deriv Q)).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [b.weight] with u hu
  exact congrArg (fun z : ℝ => z * f u ^ 2) hu

end Regular
#print axioms Regular.energy_eq
#print axioms Regular.finite
end MainPaper.Strict
