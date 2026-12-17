import DSlopeIBP
import DSlopeCancellation

/-! The two signed kernels follow by integration by parts. No assumption on
the action moments is needed for these pointwise risk identities. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA
set_option maxHeartbeats 2100000

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {S g : ℝ → ℝ}

theorem zero_identity (hs : Measurable S) (s : ℝ) :
    risk (fit ν S) s = ∫ z, kernel ν S s z z ∂noise := by
  let g := fit ν S
  let f := drift (err g s) (fun z => variance ν S g (s+z)) 1 0
  have hi : Integrable f volume ∧ (∫ z, f z) = 0 :=
    fit_integration hs s (by norm_num) (by norm_num)
  have he : (fun z => kernel ν S s z z*phi z) = fun z => riskAt g s z + f z := by
    ext z
    rw [fit_kernel hs]
    unfold f g riskAt err drift
    ring
  rw [noise_int,he,integral_add ((fit_estimator hs).int_risk _) hi.1,hi.2,add_zero]
  rfl

lemma transform (hs : Measurable S) (s z : ℝ) :
    let g := fit ν S
    let f := drift (err g s) (fun z => variance ν S g (s+z)) (1/4) 1
    (z^2+1/4)*combo ν S s z*phi z =
      curveAt g s z+1.25*riskAt g s z-2*phi z+f z := by
  dsimp only
  have h : (z^2+1/4)*Slope.D z = (z^2+1/4)*z + 2*z := by
    unfold Slope.D
    field_simp
  rw [combo,fit_kernel hs]
  unfold curveAt riskAt err drift
  linarith only [congrArg (fun a => a*(fit ν S (s+z)-s)*phi z) h]

theorem combo_identity (hs : Measurable S) (s : ℝ) :
    Integrable (combo ν S s) NormalTail.μ ∧
    curve (fit ν S) s+1.25*risk (fit ν S) s =
      2+(5/4)*(∫ z, combo ν S s z ∂NormalTail.μ) := by
  let g := fit ν S
  let f := drift (err g s) (fun z => variance ν S g (s+z)) (1/4) 1
  have hi : Integrable f volume ∧ (∫ z, f z) = 0 :=
    fit_integration hs s (by norm_num) (by norm_num)
  have hg : Estimator g := fit_estimator hs
  have hc := hg.int_curve s
  have hr := hg.int_risk s
  have h1 : Integrable (fun z => curveAt g s z+1.25*riskAt g s z) volume :=
    hc.add (hr.const_mul _)
  have h2 : Integrable (fun z => curveAt g s z+1.25*riskAt g s z-2*phi z) volume :=
    h1.sub (Tail.int_phi.const_mul _)
  have he : (fun z => (z^2+1/4)*combo ν S s z*phi z) =
      (fun z => curveAt g s z+1.25*riskAt g s z-2*phi z+f z) :=
    funext fun z => transform hs s z
  constructor
  · apply NormalTail.integrable_tilt
    apply ((h2.add hi.1).const_mul (4/5)).congr
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [Pi.add_apply,← congrFun he z]
    unfold NormalTail.tilt NormalTail.φ NormalTail.c phi
    rw [show π/((1:ℝ)/2) = 2*π by ring,show -(1/2:ℝ)*z^2 = -z^2/2 by ring]
    ring
  · rw [tilt_int,integral_const_mul,he,integral_add h2 hi.1,hi.2,
      integral_sub h1 (Tail.int_phi.const_mul _),integral_add hc (hr.const_mul _),
      integral_const_mul,integral_const_mul,phi_integral]
    change curve g s + 1.25*risk g s = _
    unfold curve risk
    ring

theorem fitted (ν : Measure ℝ) [IsProbabilityMeasure ν] (hs : Measurable S) :
    Fitted ν S (fit ν S) :=
  ⟨hs,fit_estimator hs,fun _ => rfl,fit_score hs,variance_measurable hs,post_product hs,
    zero_identity hs,fun s => (combo_identity hs s).2,fun s => (combo_identity hs s).1⟩

theorem fitted_of_mean (hs : Measurable S)
    (hm : ∀ y, g y = ∫ x, S x ∂posterior ν S y) : Fitted ν S g := by
  rw [show g = fit ν S from funext hm]
  exact fitted ν hs

#print axioms fitted
#print axioms fitted_of_mean
end AppendixD.Bayes
