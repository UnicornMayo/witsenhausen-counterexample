import BIntegral

/-! The state marginal and an integrable control-cost bound suffice for
both second moments. No condition on a receiver estimator is needed. -/
noncomputable section
namespace AppendixB
open MeasureTheory ProbabilityTheory

theorem state_moment {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (hx : P.map Prod.fst = gaussianReal 0 25) :
    Integrable (fun p : (ℝ × ℝ) × ℝ => p.1.1^2) (P.prod (gaussianReal 0 1)) := by
  have hi : Integrable (fun x : ℝ => x^2) (P.map Prod.fst) := by
    rw [hx]
    exact (memLp_id_gaussianReal' (μ:=0) (v:=25) 2 (by norm_num)).integrable_sq
  exact (hi.comp_measurable measurable_fst).comp_fst _

theorem action_moment {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {f : (ℝ × ℝ) × ℝ → ℝ} (hx : P.map Prod.fst = gaussianReal 0 25)
    (hf : Integrable f (P.prod (gaussianReal 0 1)))
    (h : ∀ p, (1/25)*(p.1.2-p.1.1)^2 ≤ f p) :
    Integrable (fun p => p.1.2^2) (P.prod (gaussianReal 0 1)) := by
  apply (((state_moment hx).const_mul 2).add (hf.const_mul 50)).mono_nonneg
  · fun_prop
  · exact Filter.Eventually.of_forall fun p => sq_nonneg _
  · refine Filter.Eventually.of_forall fun p => ?_
    change p.1.2^2 ≤ 2*p.1.1^2 + 50*f p
    linarith only [h p,sq_nonneg (p.1.2 - 2*p.1.1)]

#print axioms state_moment
#print axioms action_moment
end AppendixB
