import ESpaceDerivative
import DOverlapScore

/-! Integrating translation sensitivity on a restricted half-line. -/
noncomputable section
namespace AppendixE.Space
open AppendixA AppendixD Bayes Force Real Set MeasureTheory ProbabilityTheory Filter
set_option maxHeartbeats 2000000
variable {S g : ℝ → ℝ} {s x z q : ℝ}

theorem quartic_int (h : Response S g) (C : ℝ) :
    Integrable (fun x => (C*(1+(S x)^2))^2) source := by
  have h4 : Integrable (fun x => x^4) source := by
    have h0 := (memLp_id_gaussianReal' (μ:=0) (v:=25) 4 (by norm_num)).integrable_norm_pow
      (p:=4) (by norm_num)
    simpa only [id,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using h0
  let B := 1+50*risk g 0
  have hh : Integrable (fun x => C^2*(B^2+8*B*x^2+16*x^4)) source :=
    (((integrable_const _).add (state_sq_int.const_mul _)).add (h4.const_mul _)).const_mul _
  have hm := h.fit.measurable
  apply hh.mono_nonneg (by fun_prop) (.of_forall fun x => sq_nonneg _)
  refine .of_forall fun x => ?_
  have hi := h.best x 0
  unfold cost at hi
  have hb : 1+S x^2 ≤ B+4*x^2 := by
    unfold B
    linarith only [hi,risk_nonneg g (S x),sq_nonneg (S x-2*x)]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hb 2).trans_eq (by ring))
    (sq_nonneg _)

theorem trans_joint (h : Response S g) (q : ℝ) :
    Integrable (Function.uncurry fun x y => trans S g (S x) y) ((right q).prod volume) := by
  obtain ⟨C,hp,hc⟩ := growth h
  have hm := h.fit.regular.measurable
  have hs := h.fit.measurable
  have hv := h.fit.var_measurable
  apply (integrable_prod_iff (by unfold Function.uncurry trans phi; fun_prop)).mpr
  refine ⟨.of_forall fun x => ?_,?_⟩
  · simpa only [add_neg_cancel_left,Function.uncurry] using (trans_int h (S x)).comp_add_left (-S x)
  have hi := ((quartic_int h C).restrict (s:=Ici q)).mul_const (∫ z, envelope 1 z)
  apply hi.mono_nonneg
  · have hm' : Measurable (fun p : ℝ × ℝ => ‖trans S g (S p.1) p.2‖) := by unfold trans phi; fun_prop
    exact (show StronglyMeasurable (fun x => ∫ y, ‖trans S g (S x) y‖) from hm'.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  · exact .of_forall fun _ => integral_nonneg fun _ => norm_nonneg _
  refine .of_forall fun x => ?_
  change (∫ y, ‖trans S g (S x) y‖) ≤ (C*(1+S x^2))^2*(∫ z, envelope 1 z)
  rw [←integral_add_left_eq_self _ (S x),←integral_const_mul]
  apply integral_mono (trans_int h _).norm ((env_integrable 1).const_mul _)
  intro z
  exact (trans_envelope hc (S x) z).trans_eq (by unfold envelope; ring)

theorem trans_tail (h : Response S g) (q : ℝ) :
    Integrable (fun y => ∫ x, trans S g (S x) y ∂right q) volume ∧
    0.04*(∫ x, S x-x ∂right q) = ∫ y, ∫ x, trans S g (S x) y ∂right q := by
  have hi := trans_joint h q
  refine ⟨hi.integral_prod_right,?_⟩
  rw [←integral_const_mul,←integral_integral_swap hi]
  exact integral_congr_ae (Eventually.of_forall (first h))

#print axioms trans_tail
end AppendixE.Space
