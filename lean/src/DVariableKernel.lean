import DVariable
/-! General curvature kernel, with the restricted square retained. -/
noncomputable section
namespace AppendixD.Variable
open Real Set MeasureTheory AppendixA Bayes ProbabilityTheory
set_option maxHeartbeats 1800000
variable {r : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : ℝ → ℝ}

def combo (r : ℝ) (ν : Measure ℝ) (S : ℝ → ℝ) (s z : ℝ) :=
  kernel ν S s z (D r z)

theorem kernel_identity (hr : 5/4 ≤ r) (hs : Measurable S) (s : ℝ) :
    Integrable (combo r ν S s) (μ r) ∧
    curve (fit ν S) s + r*risk (fit ν S) s = 2+r*(∫ z, combo r ν S s z ∂μ r) := by
  let g := fit ν S
  let v := fun z => variance ν S g (s+z)
  let f := drift (err g s) v 1 0
  let h := drift (err g s) v 0 1
  have hi : Integrable f volume ∧ (∫ z, f z) = 0 :=
    fit_integration hs s (by norm_num) (by norm_num)
  have hj : Integrable h volume ∧ (∫ z, h z) = 0 :=
    fit_integration hs s (by norm_num) (by norm_num)
  have hg : Estimator g := fit_estimator hs
  have hc := hg.int_curve s
  have hx := hg.int_risk s
  have h1 : Integrable (fun z => curveAt g s z+r*riskAt g s z) volume :=
    hc.add (hx.const_mul _)
  have h2 : Integrable (fun z => curveAt g s z+r*riskAt g s z-2*phi z) volume :=
    h1.sub (Tail.int_phi.const_mul _)
  have h3 : Integrable (fun z => curveAt g s z+r*riskAt g s z-2*phi z+(r-1)*f z) volume :=
    h2.add (hi.1.const_mul _)
  have he : (fun z => q r z*combo r ν S s z*phi z) =
      fun z => curveAt g s z+r*riskAt g s z-2*phi z+(r-1)*f z+h z := by
    ext z
    have hz : q r z*D r z = q r z*z+2*z := by
      rw [D,mul_add,mul_div_cancel₀ _ (qpos hr z).ne']
    rw [combo,fit_kernel hs]
    unfold f h v g curveAt riskAt err drift
    have hh := congrArg (fun u => u*(fit ν S (s+z)-s)*phi z) hz
    unfold q at hh ⊢
    linarith only [hh]
  constructor
  · apply int hr
    rw [he]
    exact h3.add hj.1
  · rw [expectation hr,he,integral_add h3 hj.1,hj.2,
      integral_add h2 (hi.1.const_mul _),integral_sub h1 (Tail.int_phi.const_mul _),
      integral_add hc (hx.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,
      hi.2,phi_integral]
    change curve g s + r*risk g s = _
    unfold curve risk
    ring

theorem isolated {a b : ℝ} (hr : 5/4 ≤ r) (h : Band ν S a b) (s : ℝ) :
    r*(∫ z, combo r ν S s z ∂μ r) =
      r*(∫ z, (fit ν S (s+z)-s)^2 ∂μ r) - 4*n ν S (fit ν S) s := by
  let g := fit ν S
  have hf : Fitted ν S g := fitted _ h.measurable
  have hi : Integrable (fun z => z*(g (s+z)-s)*phi z) volume := by
    have hm := hf.regular.int_risk s
    have hz := int_moment 2
    have hg := hf.regular.measurable
    apply (hz.add hm).mono' (by unfold phi; fun_prop)
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (phi_pos z)]
    simp only [Pi.add_apply,riskAt,err,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (phi_pos z).le
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (z+(g (s+z)-s)),sq_nonneg (z-(g (s+z)-s)),sq_nonneg z]
  have he := (kernel_identity (ν:=ν) hr h.measurable s).2
  have ha := hf.cancel h s
  rw [noise_int] at ha
  have hq : (fun z => q r z*(g (s+z)-s)^2*phi z) =
      fun z => curveAt g s z+r*riskAt g s z+4*(z*(g (s+z)-s)*phi z)-2*phi z := by
    ext z; unfold q curveAt riskAt err; ring
  have hc := hf.regular.int_curve s
  have hx := hf.regular.int_risk s
  have hu : Integrable (fun z => curveAt g s z+r*riskAt g s z) volume :=
    hc.add (hx.const_mul _)
  have hv : Integrable (fun z => curveAt g s z+r*riskAt g s z+4*(z*(g (s+z)-s)*phi z)) volume :=
    hu.add (hi.const_mul _)
  change _ = r*(∫ z, (g (s+z)-s)^2 ∂μ r) - 4*n ν S g s
  rw [expectation hr (fun z => (g (s+z)-s)^2),hq,integral_sub hv (Tail.int_phi.const_mul _),
    integral_add hu (hi.const_mul _),integral_add hc (hx.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,ha,phi_integral]
  unfold risk curve at he
  unfold g
  linarith only [he]
end AppendixD.Variable
