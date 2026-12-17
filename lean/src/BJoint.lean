import BIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! A joint distribution of the initial state X and the sender's action V.
The external noise is an independent standard Gaussian. -/
noncomputable section
namespace AppendixB
open AppendixA AppendixC.Source Set MeasureTheory ProbabilityTheory
set_option maxHeartbeats 1500000

variable {g : ℝ → ℝ} {P : Measure (ℝ × ℝ)}

theorem value_nonneg (hg : Estimator g) (x : ℝ) : 0 ≤ H g x := by
  obtain ⟨s,h⟩ := minimum_exists hg x
  rw [value_eq h,cost]
  exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (risk_nonneg g _)

theorem joint_bound (hg : Estimator g) (hx : P.map Prod.fst = gaussianReal 0 25)
    (hc : Integrable (fun p : ℝ × ℝ => cost g p.1 p.2) P) :
    restrictedValue g ≤ ∫ p : ℝ × ℝ, cost g p.1 p.2 ∂P := by
  have hi : Integrable ((H g) ∘ Prod.fst) P := by
    refine hc.mono_nonneg ((value_continuous hg).comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => value_nonneg hg p.1)
      (Filter.Eventually.of_forall fun p => value_le hg p.1 p.2)
  have hmap := (integrable_map_measure (value_continuous hg).aestronglyMeasurable
    measurable_fst.aemeasurable).mpr hi
  rw [hx] at hmap
  unfold restrictedValue
  apply le_trans (setIntegral_le_integral hmap (Filter.Eventually.of_forall (value_nonneg hg)))
  rw [← hx,integral_map measurable_fst.aemeasurable (value_continuous hg).aestronglyMeasurable]
  exact integral_mono hi hc (fun p => value_le hg p.1 p.2)

theorem noise_cost (hg : Estimator g) (x v : ℝ) :
    (∫ z, (1/25)*(v-x)^2+(v-g (v+z))^2 ∂gaussianReal 0 1) = cost g x v := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have h (z : ℝ) : gaussianPDFReal 0 1 z = phi z := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,phi,div_eq_mul_inv]
    ring
  simp only [smul_eq_mul,h]
  have he (z : ℝ) : phi z*((1/25)*(v-x)^2+(v-g (v+z))^2) =
      (1/25)*(v-x)^2 * phi z + riskAt g v z := by unfold riskAt err; ring
  simp only [he]
  rw [integral_add (Tail.int_phi.const_mul _) (hg.int_risk v),
    integral_const_mul,phi_integral,mul_one]
  rfl

theorem independent_bound [IsProbabilityMeasure P] (hg : Estimator g)
    (hx : P.map Prod.fst = gaussianReal 0 25)
    {f : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ∀ p, f p = (1/25)*(p.1.2-p.1.1)^2+(p.1.2-g (p.1.2+p.2))^2)
    (hc : Integrable f (P.prod (gaussianReal 0 1))) :
    restrictedValue g ≤ ∫ p, f p ∂P.prod (gaussianReal 0 1) := by
  have he : (fun p => ∫ z, f (p,z) ∂gaussianReal 0 1) = fun p => cost g p.1 p.2 := by
    funext p
    simp only [hf]
    exact noise_cost hg _ _
  have hi := hc.integral_prod_left
  rw [he] at hi
  rw [integral_prod f hc,he]
  exact joint_bound hg hx hi
#print axioms independent_bound
end AppendixB
