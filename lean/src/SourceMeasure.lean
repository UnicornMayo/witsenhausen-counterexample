import SourceIntegral
import SourceHats
import SourceNet
import Mathlib.Probability.Distributions.Gaussian.Real

/- Exact area of every hat with respect to the original Gaussian source
restricted to the comparison window. The normalization is included here. -/
noncomputable section
namespace AppendixC.Source
open Real MeasureTheory ProbabilityTheory SourceBox

abbrev sourceMeasure : Measure ℝ := (gaussianReal 0 25).restrict (Set.Icc (-20) 20)

lemma source_mass : sourceMeasure.real Set.univ ≤ 1 := by
  unfold sourceMeasure
  rw [measureReal_restrict_apply MeasurableSet.univ]
  exact measureReal_le_one

lemma source_support : ∀ᵐ x ∂sourceMeasure, x ∈ Set.Icc (-20:ℝ) 20 :=
  ae_restrict_mem measurableSet_Icc

lemma source_integrable (i : Node) : Integrable (tent i) sourceMeasure :=
  (show Continuous (tent i) by unfold tent; fun_prop).integrableOn_Icc

private lemma tent_scaled (i : Node) (t : ℝ) :
    5 * (gaussianPDFReal 0 25 (5*t) * tent i (5*t)) =
      tentCore i.val t / √(2*π) := by
  have hs : √(25:ℝ) = 5 := by
    rw [show (25:ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold tentCore tent gaussianPDFReal Tilt.core
  rw [show ((25:NNReal):ℝ) = 25 by norm_num, Real.sqrt_mul (by positivity), hs, sub_zero,
    show -((5*t)^2)/(2*25) = -(t^2)/2 by ring, show 80*(5*t) = 400*t by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem source_hat (i : Node) :
    (∫ x, tent i x ∂sourceMeasure) = realHat i.val.natAbs / √(2*π) := by
  have hm := Finset.mem_Icc.mp i.property
  have hi : i.val.natAbs ≤ 1600 := by omega
  unfold sourceMeasure
  rw [gaussianReal_of_var_ne_zero _ (by norm_num),
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top) _ measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-20:ℝ) ≤ 20),
    realHat_signed _ hi, ← intervalIntegral.integral_div]
  simp_rw [toReal_gaussianPDF, smul_eq_mul]
  have h := intervalIntegral.smul_integral_comp_mul_left (a:=(-4:ℝ)) (b:=4)
    (fun x => gaussianPDFReal 0 25 x * tent i x) 5
  rw [show (5:ℝ)*(-4) = -20 by norm_num, show (5:ℝ)*4 = 20 by norm_num, smul_eq_mul,
    ← intervalIntegral.integral_const_mul] at h
  rw [← h]
  exact intervalIntegral.integral_congr (fun x _ => tent_scaled i x)

theorem source_hat_floor (i : Node) (v : ℤ)
    (hv : v = ⌊Tilt.scale * realHat i.val.natAbs⌋) :
    (v:ℝ) / S ≤ ∫ x, tent i x ∂sourceMeasure := by
  rw [source_hat, hv, div_le_iff₀ (by norm_num [S])]
  apply (Int.floor_le _).trans
  unfold Tilt.scale S
  push_cast
  exact le_of_eq (by ring)

end AppendixC.Source
