import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity

/-! Normalized quantiles for arbitrary continuous strictly positive integrable densities.
The definition via an oriented primitive avoids all differentiation at infinite endpoints. -/
noncomputable section
namespace AppendixB.Prekopa
open MeasureTheory Real Filter Topology Set
set_option maxHeartbeats 1400000

def cdf (f : ℝ → ℝ) (x : ℝ) :=
  ((∫ y in Iic 0, f y) + ∫ y in (0:ℝ)..x, f y)/(∫ y, f y)
def quant (f : ℝ → ℝ) := Function.invFun (cdf f)
def speed (f : ℝ → ℝ) (u : ℝ) := (∫ y, f y)/f (quant f u)

variable {f : ℝ → ℝ} {u : ℝ}

theorem mass_pos (hf : Continuous f) (hi : Integrable f volume) (hp : ∀ x, 0 < f x) :
    0 < ∫ x, f x :=
  integral_pos_of_integrable_nonneg_nonzero hf hi (fun x => (hp x).le) (hp 0).ne'

theorem deriv_cdf (hf : Continuous f) (x : ℝ) :
    HasDerivAt (cdf f) (f x/(∫ y, f y)) x := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  exact (hd.const_add (∫ y in Iic 0, f y)).div_const (∫ y, f y)

theorem cdf_continuous (hf : Continuous f) : Continuous (cdf f) :=
  continuous_iff_continuousAt.mpr (fun x => (deriv_cdf hf x).continuousAt)

theorem cdf_strict (hf : Continuous f) (hi : Integrable f volume) (hp : ∀ x, 0 < f x) :
    StrictMono (cdf f) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(deriv_cdf hf x).deriv]
  exact div_pos (hp x) (mass_pos hf hi hp)

theorem cdf_top (hf : Continuous f) (hi : Integrable f volume) (hp : ∀ x, 0 < f x) :
    Tendsto (cdf f) atTop (𝓝 1) := by
  have hh := ((intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn tendsto_id).const_add
    (∫ y in Iic 0, f y)).div_const (∫ y, f y)
  have he := integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) hi
  rw [compl_Iic] at he
  rw [he,div_self (mass_pos hf hi hp).ne'] at hh
  exact hh

theorem cdf_bot (hi : Integrable f volume) : Tendsto (cdf f) atBot (𝓝 0) := by
  have hh := ((intervalIntegral_tendsto_integral_Iic 0 hi.integrableOn tendsto_id).const_sub
    (∫ y in Iic 0, f y)).div_const (∫ y, f y)
  rw [sub_self,zero_div] at hh
  apply hh.congr
  intro x
  rw [cdf, intervalIntegral.integral_symm,sub_neg_eq_add]
  rfl

theorem cdf_quant (hf : Continuous f) (hi : Integrable f volume) (hp : ∀ x, 0 < f x)
    (hu : u ∈ Ioo (0:ℝ) 1) : cdf f (quant f u) = u := by
  obtain ⟨x,hx⟩ := ((cdf_bot hi).eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨y,hy⟩ := ((cdf_top hf hi hp).eventually (lt_mem_nhds hu.2)).exists
  exact Function.invFun_eq (intermediate_value_univ x y (cdf_continuous hf) ⟨hx.le,hy.le⟩)

theorem strict_quant (hf : Continuous f) (hi : Integrable f volume) (hp : ∀ x, 0 < f x) :
    StrictMonoOn (quant f) (Ioo 0 1) := by
  intro x hx y hy hxy
  rw [← (cdf_strict hf hi hp).lt_iff_lt,cdf_quant hf hi hp hx,cdf_quant hf hi hp hy]
  exact hxy

theorem deriv_quant (hf : Continuous f) (hi : Integrable f volume) (hp : ∀ x, 0 < f x)
    (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivAt (quant f) (speed f u) u := by
  have ho := isOpen_Ioo.mem_nhds hu
  have hq : ContinuousAt (quant f) u := by
    apply (strict_quant hf hi hp).continuousAt_of_image_mem_nhds ho
    have hs : cdf f ⁻¹' Ioo 0 1 ⊆ quant f '' Ioo 0 1 :=
      fun x hx => ⟨cdf f x,hx,Function.leftInverse_invFun (cdf_strict hf hi hp).injective x⟩
    apply Filter.mem_of_superset _ hs
    apply (cdf_continuous hf).continuousAt.preimage_mem_nhds
    rwa [cdf_quant hf hi hp hu]
  rw [speed,← inv_div]
  refine HasDerivAt.of_local_left_inverse hq (deriv_cdf hf (quant f u))
    (div_pos (hp _) (mass_pos hf hi hp)).ne' ?_
  filter_upwards [ho] with v hv
  exact cdf_quant hf hi hp hv

#print axioms deriv_quant
end AppendixB.Prekopa
