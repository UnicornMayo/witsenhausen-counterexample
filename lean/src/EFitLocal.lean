import EFitGroupBudget
import EFitPairBudget

/-! Integrated local price comparison with an arbitrary physical
estimator. This allows separate terminal credits for both rays. -/
noncomputable section
namespace AppendixE.Fit
open Real MeasureTheory Set AppendixA AppendixD
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600

variable {S g f : ℝ → ℝ} {y z p q : ℝ}

theorem balance_cost (hs : Response S g) (hr : Retained S g y p q z)
    (hf : Estimator f) :
    (∫ x in Icc p q, cost f x (S x) ∂Bayes.source) =
    (∫ x in Icc p q, 0.04*(x-S x)^2 ∂Bayes.source) +
      mass p q*(displacement hs hr 1 (by norm_num)).avg (shift f z) := by
  have hp := hr.seg.left.trans hr.seg.right
  let _ := Bayes.group_prob hp
  have hh := (hr.seg.model hs.analytic).band hs.fit.measurable
  have hm := hs.fit.measurable
  have hi : Integrable (fun x => 0.04*(x-S x)^2) (Bayes.group p q) := by
    have hi₁ := (Bayes.group_id p q).int (f:=fun x => x^2) (by fun_prop)
    have hi₂ := hh.int (f:=fun x => x^2) (by fun_prop)
    apply (hi₁.add hi₂).mono_nonneg (by fun_prop) (.of_forall fun _ => by positivity)
    exact .of_forall fun x => by
      change 0.04*(x-S x)^2 ≤ x^2 + S x^2
      linarith only [sq_nonneg (x+S x),sq_nonneg x,sq_nonneg (S x)]
  have hj := hh.int (f:=risk f) (continuous_iff_continuousAt.mpr fun x =>
    (hf.risk_diff x).continuousAt)
  have hs' : Continuous (risk (shift f z)) :=
    continuous_iff_continuousAt.mpr fun x => ((shift_est hf z).risk_diff x).continuousAt
  rw [restrict_eq hp,restrict_eq hp,←scaled hp,←scaled hp,Law.avg,
    int_displacement _ _ _ _ hs'.measurable]
  simp_rw [one_mul,shift_risk]
  rw [←mul_add,←integral_add hi hj]
  congr 1
  exact integral_congr_ae (.of_forall fun x => by dsimp only [cost];ring)

theorem portal_local (h : Price.nominalPredictor.ReferenceBounds)
    (hs : Response S g) (hr : Retained S g y p q z) (hz : |z| ≤ 26)
    (hl : z-p ∈ Icc 1.9 4.81) (hu : q-z ∈ Icc 1.9 4.81) (l r : Slot)
    (ha : l.active = true ∨ r.active = true) (hf : Estimator f) :
    0.16691*mass p q +
      (∫ x in Icc p q, (Price.localGroup z (Price.neg (l.facing (-z))) (r.facing z)).paid x (S x)
        ∂Bayes.source) +
      portal l r (-z) (-q) (-p) (displacement hs hr (-1) (by norm_num)) (reflect f) +
      portal r l z p q (displacement hs hr 1 (by norm_num)) f ≤
    (∫ x in Icc p q, cost f x (S x) ∂Bayes.source) := by
  obtain ⟨ha',hb'⟩ := Band.both hz h hl hu
  have ht := balance_of_strips h hs hr hz l r ha' hb'
  have hi := mul_le_mul_of_nonneg_left
    ((opposites hs hr).budget (shift_est hf z) l.active r.active ha)
    (mass_pos (hr.seg.left.trans hr.seg.right)).le
  rw [portal,portal,shift_neg,Band.mass_refl,Slot.net,mirror_debit,balance_cost hs hr hf]
  linarith only [ht,hi]

#print axioms balance_cost
#print axioms portal_local
#print axioms portal_pair
#print axioms mirror_displacement
end AppendixE.Fit
