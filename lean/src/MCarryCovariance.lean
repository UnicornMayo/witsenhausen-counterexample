import MCarryRefit
import MCarryDensity
import Mathlib.Probability.Moments.Covariance

/-! Conditional covariance in the observation formula following Theorem 3.2.
The original posterior on rank space retains the joint law of the action
and the change in its weight, including within constant-action groups. -/
noncomputable section
namespace MainPaper.Carry
open MeasureTheory AppendixA AppendixD.Bayes AppendixF ProbabilityTheory
set_option maxHeartbeats 1800000

variable (D : Shift) {T : ℝ → ℝ}

theorem g_rank_eq (hT : Measurable T) (y : ℝ) :
    Mix.g (R.map T) y = ∫ u, T u ∂posterior R T y := by
  have hm : Measurable (fun s => phi (y-s)*s) := by unfold phi; fun_prop
  rw [Mix.g, p_rank_eq hT, posterior_integral hT y T, Mix.q,
    integral_map hT.aemeasurable hm.aestronglyMeasurable]
  rfl

/-- Subtracting a constant from the weight is immaterial after centering T. -/
private theorem centered_product (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable T μ) (c : ℝ) :
    Integrable (fun u => (T u - ∫ r, T r ∂μ) * (D.w u - c)) μ ∧
    (∫ u, (T u - ∫ r, T r ∂μ) * (D.w u - c) ∂μ) =
      ∫ u, (T u - ∫ r, T r ∂μ) * D.w u ∂μ := by
  obtain ⟨C,hC⟩ := D.bounded
  have hz : Integrable (fun u => T u - ∫ r, T r ∂μ) μ := hi.sub (integrable_const _)
  have hiw := hz.mul_bdd D.meas.aestronglyMeasurable (c := C)
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (D.nonneg u)]; exact hC u)
  simp_rw [mul_sub]
  refine ⟨hiw.sub (hz.mul_const c), ?_⟩
  rw [integral_sub hiw (hz.mul_const c), integral_mul_const,
    integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_self, zero_mul, sub_zero]

theorem conditional_product (hT : Measurable T) (y : ℝ) :
    Integrable (fun u => (T u - Mix.g (R.map T) y) * (D.w u - 1)) (posterior R T y) ∧
    (∫ u, (T u - Mix.g (R.map T) y) * (D.w u - 1) ∂posterior R T y) =
      covariance T D.w (posterior R T y) := by
  have := post_prob (ν:=R) hT y
  have hh := centered_product D (posterior R T y) (post_1 hT y)
  rw [g_rank_eq hT]
  exact ⟨(hh 1).1, (hh 1).2.trans (hh (∫ u, D.w u ∂posterior R T y)).2.symm⟩

theorem Uchange_covariance (hT : Measurable T) (y : ℝ) :
    Uchange D T y / Mix.p (R.map T) y = covariance T D.w (posterior R T y) := by
  rw [← (conditional_product D hT y).2, posterior_integral hT, p_rank_eq hT, Uchange]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [lk]
  ring

theorem posterior_weight_pos (hT : Measurable T) (y : ℝ) :
    0 < ∫ u, D.w u ∂posterior R T y := by
  have h := Mix.p_pos (moved_ne D hT) y
  rw [D.relative_p hT] at h
  exact pos_of_mul_pos_right h (Mix.p_pos (law_ne hT) y).le

theorem saving_point (hT : Measurable T) (y : ℝ) :
    (Uchange D T y)^2 / Mix.p (R.map (T ∘ D.v.symm)) y =
      Mix.p (R.map T) y * (covariance T D.w (posterior R T y))^2 /
        (∫ u, D.w u ∂posterior R T y) := by
  have hp := (Mix.p_pos (law_ne hT) y).ne'
  have hw := (posterior_weight_pos D hT y).ne'
  rw [← Uchange_covariance D hT, D.relative_p hT]
  field_simp

theorem covariance_saving (hT : Measurable T) (h₂ : MemLp T 2 R) :
    Integrable (fun y => Mix.p (R.map T) y * (covariance T D.w (posterior R T y))^2 /
      (∫ u, D.w u ∂posterior R T y)) volume ∧
    (∫ y, (Uchange D T y)^2 / Mix.p (R.map (T ∘ D.v.symm)) y) =
      ∫ y, Mix.p (R.map T) y * (covariance T D.w (posterior R T y))^2 /
        (∫ u, D.w u ∂posterior R T y) := by
  have he := ae_of_all volume (saving_point D hT)
  exact ⟨(saving_int D hT h₂).congr he, integral_congr_ae he⟩

#print axioms g_rank_eq
#print axioms conditional_product
#print axioms Uchange_covariance
#print axioms posterior_weight_pos
#print axioms saving_point
#print axioms covariance_saving
end MainPaper.Carry
