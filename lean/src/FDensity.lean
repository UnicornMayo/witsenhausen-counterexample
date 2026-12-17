import FMix
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Recovering the finite action measure from its observation density. -/
noncomputable section
namespace AppendixF.Mix
open MeasureTheory AppendixA AppendixD.Bayes ProbabilityTheory Set
set_option maxHeartbeats 2000000

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem conv_test (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ENNReal} (hf : Measurable f) :
    (∫⁻ y, f y ∂(μ ∗ noise)) = ∫⁻ y, ENNReal.ofReal (p μ y) * f y := by
  let h : ℝ → ℝ → ENNReal := fun s y => ENNReal.ofReal (lk id y s)*f y
  have hh : Measurable (Function.uncurry h) := by
    unfold Function.uncurry h lk phi
    fun_prop
  calc
    _ = ∫⁻ s, ∫⁻ y, h s y ∂volume ∂μ := by
      rw [Measure.lintegral_conv hf]
      apply lintegral_congr
      intro s
      have hp : Measurable (gaussianPDF 0 1) := by
        unfold gaussianPDF gaussianPDFReal
        fun_prop
      have hn : noise = volume.withDensity (gaussianPDF 0 1) :=
        gaussianReal_of_var_ne_zero _ one_ne_zero
      rw [hn,lintegral_withDensity_eq_lintegral_mul _ hp (by fun_prop),
        ← lintegral_add_left_eq_self (h s) s]
      apply lintegral_congr
      intro z
      have hφ : gaussianPDFReal 0 1 z = phi z := by
        simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,phi,div_eq_mul_inv]
        ring
      simp only [Pi.mul_apply,h,gaussianPDF,lk,id_eq,add_sub_cancel_left,hφ]
    _ = _ := by
      rw [lintegral_lintegral_swap hh.aemeasurable]
      apply lintegral_congr
      intro y
      unfold h p den
      rw [lintegral_mul_const _ (lk_meas measurable_id y).ennreal_ofReal,
        ofReal_integral_eq_lintegral_ofReal (lk_int measurable_id y)
          (Filter.Eventually.of_forall (fun x => (lk_pos _ _ x).le))]

theorem injective (h : p μ = p ν) : μ = ν := by
  have he : μ ∗ noise = ν ∗ noise := by
    apply Measure.ext
    intro s hs
    rw [← lintegral_indicator_one hs,← lintegral_indicator_one (μ:=ν ∗ noise) hs,
      conv_test μ (by fun_prop),conv_test ν (by fun_prop),h]
  apply Measure.ext_of_charFun
  funext t
  have hh := congrArg (fun ρ => charFun ρ t) he
  rw [charFun_conv,charFun_conv,noise,charFun_gaussianReal] at hh
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) hh

#print axioms injective
end AppendixF.Mix
