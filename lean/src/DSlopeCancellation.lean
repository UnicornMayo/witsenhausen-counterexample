import DSlopeMoments

/-! The centering cancellation follows from the zeroth signed kernel.
The midpoint estimate uses the full variance, including the spread of the fitted means. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA
set_option maxHeartbeats 2200000
local instance : IsProbabilityMeasure NormalTail.μ := NormalTail.probability

theorem noise_int (f : ℝ → ℝ) :
    (∫ z, f z ∂noise) = ∫ z, f z * phi z := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have h (z : ℝ) : gaussianPDFReal 0 1 z = phi z := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,phi,div_eq_mul_inv]
    ring
  simp only [smul_eq_mul,h,mul_comm]

theorem noise_sq : (∫ z, z^2 ∂noise) = 1 := by
  rw [noise_int]
  simpa only [Nat.cast_zero,zero_add,one_mul,Free.mass,Free.basis] using
    (show (∫ y, Free.basis 2 y) = 1 by rw [Free.recur,Free.mass]; norm_num)

theorem noise_sq_int : Integrable (fun z => z^2) noise :=
  (memLp_id_gaussianReal' (μ:=0) (v:=1) 2 (by norm_num)).integrable_sq

theorem noise_id : Integrable (fun z => z) noise :=
  (memLp_id_gaussianReal' (μ:=0) (v:=1) 2 (by norm_num)).integrable (by norm_num)

theorem tilt_int (f : ℝ → ℝ) :
    (∫ z, f z ∂NormalTail.μ) = ∫ z, 4/5*((z^2+1/4)*f z*phi z) := by
  unfold NormalTail.μ
  rw [integral_withDensity_eq_integral_toReal_smul NormalTail.measurable_ρ
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [NormalTail.ρ,ENNReal.toReal_ofReal (NormalTail.tilt_pos _).le,smul_eq_mul]
  congr 1
  ext z
  unfold NormalTail.tilt NormalTail.φ NormalTail.c phi
  rw [show π/((1:ℝ)/2) = 2*π by ring,show -(1/2:ℝ)*z^2 = -z^2/2 by ring]
  ring

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {S g : ℝ → ℝ} {a b : ℝ}

theorem Fitted.bounded_int {ξ : Measure ℝ} [IsFiniteMeasure ξ] (hf : Fitted ν S g)
    (h : Band ν S a b) (s : ℝ) {f : ℝ → ℝ} (hc : Continuous f) :
    Integrable (fun z => f (g (s+z))) ξ := by
  have hg : Band ξ (fun z => g (s+z)) a b :=
    ⟨hf.regular.measurable.comp (measurable_const.add measurable_id),
      Filter.Eventually.of_forall fun z => hf.bounded h (s+z)⟩
  exact hg.int hc

theorem Fitted.zm_int (hf : Fitted ν S g) (h : Band ν S a b) (s c : ℝ) :
    Integrable (fun z => z*(g (s+z)-c)) noise := by
  have hm := hf.bounded_int (ξ:=noise) h s (f:=fun v => (v-c)^2) (by fun_prop)
  have hg := hf.regular.measurable
  apply (noise_sq_int.add hm).mono' (by fun_prop)
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs,abs_le]
  simp only [Pi.add_apply]
  constructor <;> nlinarith only [sq_nonneg (z+(g (s+z)-c)),sq_nonneg (z-(g (s+z)-c)),sq_nonneg z]

theorem Fitted.cancel (hf : Fitted ν S g) (h : Band ν S a b) (s : ℝ) :
    (∫ z, z*(g (s+z)-s) ∂noise) = n ν S g s := by
  have hm := hf.bounded_int (ξ:=noise) h s (f:=fun v => (v-s)^2) (by fun_prop)
  have hu := hf.var_int h s
  have hv : Integrable (fun z => variance ν S g (s+z)+(g (s+z)-s)^2) noise := hu.add hm
  have he : risk g s = ∫ z, (g (s+z)-s)^2 ∂noise := by rw [noise_int]; rfl
  have hh := hf.kernel_zero s
  simp_rw [hf.kernel h] at hh
  rw [integral_sub hv (hf.zm_int h s s),integral_add hu hm,he] at hh
  unfold n
  linarith only [hh]

theorem Fitted.diameter (hf : Fitted ν S g) (h : Band ν S a b) (s : ℝ) :
    4*(n ν S g s+(n ν S g s)^2) ≤ (b-a)^2 := by
  apply Slope.isolated (m:=fun z => g (s+z)-(a+b)/2)
    (hf.var_int h s) (hf.zm_int h s _) noise_sq_int (fun z => hf.midpoint h (s+z))
    rfl _ noise_sq
  have he : (fun z => z*(g (s+z)-(a+b)/2)) =
      fun z => z*(g (s+z)-s)+(s-(a+b)/2)*z := by ext z; ring
  rw [he,integral_add (hf.zm_int h s s) (noise_id.const_mul _),integral_const_mul,
    hf.cancel h,integral_id_gaussianReal,mul_zero,add_zero]
  rfl

theorem Fitted.isolated (hf : Fitted ν S g) (h : Band ν S a b) (s : ℝ) :
    (5/4)*(∫ z, combo ν S s z ∂NormalTail.μ) =
      (5/4)*(∫ z, (g (s+z)-s)^2 ∂NormalTail.μ) - 4*n ν S g s := by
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
  have he := hf.kernel_combined s
  have ha := hf.cancel h s
  rw [noise_int] at ha
  have hq : (fun z => (z^2+1/4)*(g (s+z)-s)^2*phi z) =
      fun z => curveAt g s z+1.25*riskAt g s z+4*(z*(g (s+z)-s)*phi z)-2*phi z := by
    ext z; unfold curveAt riskAt err; ring
  have hc := hf.regular.int_curve s
  have hr := hf.regular.int_risk s
  have hu : Integrable (fun z => curveAt g s z+1.25*riskAt g s z) volume :=
    hc.add (hr.const_mul _)
  have hv : Integrable (fun z => curveAt g s z+1.25*riskAt g s z+4*(z*(g (s+z)-s)*phi z)) volume :=
    hu.add (hi.const_mul _)
  rw [tilt_int (fun z => (g (s+z)-s)^2),integral_const_mul,hq,integral_sub hv (Tail.int_phi.const_mul _),
    integral_add hu (hi.const_mul _),integral_add hc (hr.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,ha,phi_integral]
  unfold risk curve at he
  linarith only [he]

#print axioms Fitted.isolated
#print axioms Fitted.diameter
end AppendixD.Bayes
