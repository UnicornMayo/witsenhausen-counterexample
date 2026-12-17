import MCarryShift
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Rank change of variables for Theorem 3.2. The exceptions to
differentiability and their images are countable, hence null in the
two measures being compared. This covers arbitrary finite knots. -/
noncomputable section
namespace MainPaper.Carry
open MeasureTheory Set
set_option maxHeartbeats 1500000

theorem surjective_of_off {v : ℝ → ℝ} (hc : Continuous v)
    (hoff : ∀ u ∉ U, v u = u) : Function.Surjective v := by
  intro u
  by_cases hu : u ∈ U
  · have h : u ∈ Icc (v 0) (v 1) := by
      rw [hoff 0 (by simp [U]), hoff 1 (by simp [U])]
      exact ⟨hu.1.le, hu.2.le⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc zero_le_one hc.continuousOn h
    exact ⟨x, hx⟩
  exact ⟨u, hoff u hu⟩

theorem push_of_deriv {v w : ℝ → ℝ} (hv : StrictMono v) (hc : Continuous v)
    (hoff : ∀ u ∉ U, v u = u) {E : Set ℝ} (hE : E.Countable)
    (hd : ∀ u ∈ U \ E, HasDerivAt v (w u) u) :
    (R.withDensity (fun u => ENNReal.ofReal (w u))).map v = R := by
  ext C hC
  have hm := hc.measurable hC
  let A := v ⁻¹' C ∩ U
  have hA : MeasurableSet A := hm.inter U_meas
  have ha : A \ E =ᵐ[volume] A :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (hE.measure_zero volume))
  have hder : ∀ x ∈ A \ E, HasDerivWithinAt v (w x) (A \ E) x :=
    fun x hx => (hd x ⟨hx.1.2, hx.2⟩).hasDerivWithinAt
  have hi : v '' A = C ∩ U := by
    ext y
    constructor
    · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
      exact ⟨hu, (mem_iff_off hv.injective hoff u).mpr hu'⟩
    · obtain ⟨u,rfl⟩ := surjective_of_off hc hoff y
      exact fun hy => ⟨u, ⟨hy.1, (mem_iff_off hv.injective hoff u).mp hy.2⟩, rfl⟩
  rw [Measure.map_apply hc.measurable hC, withDensity_apply _ hm, R,
    Measure.restrict_restrict hm, Measure.restrict_apply hC,
    ← Measure.restrict_congr_set ha]
  have hj := lintegral_deriv_eq_volume_image_of_monotoneOn (hA.diff hE.measurableSet)
    hder (hv.monotone.monotoneOn _)
  rw [image_sdiff hv.injective, measure_sdiff_null ((hE.image v).measure_zero volume), hi] at hj
  exact hj

namespace Shift

def ofPieces {v w : ℝ → ℝ} (hv : StrictMono v) (hc : Continuous v)
    (hoff : ∀ u ∉ U, v u = u) (hn : ∀ u, 0 ≤ w u) (hm : Measurable w)
    (hb : ∃ C : ℝ, ∀ u, w u ≤ C) {E : Set ℝ} (hE : E.Countable)
    (hd : ∀ u ∈ U \ E, HasDerivAt v (w u) u) : Shift where
  v := hv.orderIsoOfSurjective _ (surjective_of_off hc hoff)
  off := hoff
  w := w
  nonneg := hn
  meas := hm
  bounded := hb
  push := push_of_deriv hv hc hoff hE hd

variable {f : ℝ → ℝ}

theorem smooth_deriv (hf : ContDiff ℝ 1 f) (u : ℝ) :
    HasDerivAt (fun r => r + f r) (1 + deriv f u) u :=
  (hasDerivAt_id' u).add ((hf.differentiable one_ne_zero u).hasDerivAt)

theorem smooth_off (hc : tsupport f ⊆ U) : ∀ u ∉ U, u + f u = u := by
  intro u hu
  rw [image_eq_zero_of_notMem_tsupport (fun h => hu (hc h)), add_zero]

theorem smooth_bounded (hf : ContDiff ℝ 1 f) (hc : tsupport f ⊆ U) :
    ∃ C : ℝ, ∀ u, 1 + deriv f u ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).bddAbove_image
    hf.continuous_deriv_one.continuousOn
  refine ⟨1 + max C 0, fun u => add_le_add le_rfl ?_⟩
  by_cases hu : u ∈ U
  · exact (hC ⟨u,⟨hu.1.le,hu.2.le⟩,rfl⟩).trans (le_max_left _ _)
  rw [deriv_of_notMem_tsupport (fun h => hu (hc h))]
  exact le_max_right _ _

def smooth (hf : ContDiff ℝ 1 f) (hc : tsupport f ⊆ U)
    (hp : ∀ u, 0 < 1 + deriv f u) : Shift :=
  ofPieces (v:=fun u => u + f u) (w:=fun u => 1 + deriv f u)
    (strictMono_of_deriv_pos fun u => by rw [(smooth_deriv hf u).deriv]; exact hp u)
    (continuous_id.add hf.continuous) (smooth_off hc) (fun u => (hp u).le)
    (measurable_const.add hf.continuous_deriv_one.measurable) (smooth_bounded hf hc)
    Set.countable_empty (fun u _ => smooth_deriv hf u)

variable (hf : ContDiff ℝ 1 f) (hc : tsupport f ⊆ U) (hp : ∀ u, 0 < 1 + deriv f u)

@[simp] theorem smooth_v (u : ℝ) : (smooth hf hc hp).v u = u + f u := rfl

@[simp] theorem smooth_w (u : ℝ) : (smooth hf hc hp).w u = 1 + deriv f u := rfl

include hf hc hp in
theorem smooth_push :
    (R.withDensity (fun u => ENNReal.ofReal (1 + deriv f u))).map (fun u => u + f u) = R :=
  (smooth hf hc hp).push

theorem smooth_map {T : ℝ → ℝ} (hT : Measurable T) :
    R.map (T ∘ (smooth hf hc hp).v.symm) =
      (R.withDensity (fun u => ENNReal.ofReal (1 + deriv f u))).map T :=
  (smooth hf hc hp).map_T hT

/-- The rank-weight identity for measurable tests. As usual the real
integrals are defined as zero when their integrands are not integrable. -/
theorem integral_test (D : Shift) {T q : ℝ → ℝ} (hT : Measurable T) (hq : Measurable q) :
    (∫ x, q x ∂R.map (T ∘ D.v.symm)) = ∫ u, q (T u) * D.w u ∂R := by
  rw [D.map_T hT, integral_map hT.aemeasurable hq.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul D.meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [ENNReal.toReal_ofReal (D.nonneg u), smul_eq_mul, mul_comm]

theorem smooth_test {T q : ℝ → ℝ} (hT : Measurable T) (hq : Measurable q) :
    (∫ x, q x ∂R.map (T ∘ (smooth hf hc hp).v.symm)) =
      ∫ u in U, q (T u) * (1 + deriv f u) :=
  (smooth hf hc hp).integral_test hT hq

/-- Bounded tests have finite integrals on both sides of the identity. -/
theorem bounded_test (D : Shift) {T q : ℝ → ℝ} (hT : Measurable T) (hq : Measurable q)
    {b : ℝ} (hb : ∀ x, |q x| ≤ b) :
    Integrable q (R.map (T ∘ D.v.symm)) ∧ Integrable (fun u => q (T u) * D.w u) R ∧
    (∫ x, q x ∂R.map (T ∘ D.v.symm)) = ∫ u, q (T u) * D.w u ∂R := by
  obtain ⟨C,hC⟩ := D.bounded
  refine ⟨?_, ?_, D.integral_test hT hq⟩
  · apply (integrable_const b).mono' hq.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x
  · have hm : Measurable (fun u => q (T u) * D.w u) := (hq.comp hT).mul D.meas
    apply (integrable_const (b*C)).mono' hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun u => ?_
    change ‖q (T u) * D.w u‖ ≤ b * C
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.nonneg _)]
    exact mul_le_mul (hb _) (hC _) (D.nonneg _) ((abs_nonneg _).trans (hb 0))

#print axioms bounded_test
#print axioms smooth_push
#print axioms smooth_map
#print axioms integral_test
#print axioms smooth_test
#print axioms surjective_of_off
#print axioms push_of_deriv
#print axioms ofPieces
#print axioms smooth
end Shift
end MainPaper.Carry
