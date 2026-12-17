import DResponse
import DBest
import Mathlib.MeasureTheory.Integral.Prod

/-! Express the comparison against all policy pairs directly on the
product of the initial state and the independent observation noise. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB ProbabilityTheory MeasureTheory
open Bayes (source noise)
open scoped ENNReal
set_option maxHeartbeats 1500000
variable {S T g h : ℝ → ℝ}

def lossAt (S g : ℝ → ℝ) (p : ℝ × ℝ) :=
  (1/25)*(S p.1-p.1)^2+(S p.1-g (S p.1+p.2))^2

def J (S g : ℝ → ℝ) := ∫⁻ p, ENNReal.ofReal (lossAt S g p) ∂source.prod noise

def Minimizes (S g : ℝ → ℝ) : Prop :=
  ∀ T h : ℝ → ℝ, Measurable T → Measurable h → J S g ≤ J T h

theorem loss_nonneg (S g : ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ lossAt S g p := by
  unfold lossAt
  positivity

theorem loss_measurable (hS : Measurable S) (hg : Measurable g) :
    Measurable (lossAt S g) := by unfold lossAt; fun_prop

private theorem noise_identity {x v : ℝ} (hi : Integrable (riskAt h v) volume) :
    Integrable (fun z => (1/25)*(v-x)^2+(v-h (v+z))^2) noise ∧
    (∫ z, (1/25)*(v-x)^2+(v-h (v+z))^2 ∂noise) = cost h x v := by
  have he (z : ℝ) : gaussianPDFReal 0 1 z • ((1/25)*(v-x)^2+(v-h (v+z))^2) =
      (1/25)*(v-x)^2 * phi z + riskAt h v z := by
    have hφ : gaussianPDFReal 0 1 z = phi z := by
      simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,phi,div_eq_mul_inv]
      ring
    rw [hφ,smul_eq_mul]
    unfold riskAt err
    ring
  have hc := Tail.int_phi.const_mul ((1/25)*(v-x)^2)
  unfold noise
  constructor
  · rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1:NNReal) ≠ 0),
      integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF _ _).aemeasurable
        (Filter.Eventually.of_forall fun _ => gaussianPDF_ne_top.lt_top)]
    simp only [toReal_gaussianPDF,he]
    exact hc.add hi
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [he]
  rw [integral_add hc hi,integral_const_mul,phi_integral,mul_one]
  rfl

theorem evaluate (ht : Measurable T) (hh : Measurable h)
    (hr : ∀ᵐ x ∂source, Integrable (riskAt h (T x)) volume)
    (hc : Integrable (fun x => cost h x (T x)) source) :
    J T h = ENNReal.ofReal (∫ x, cost h x (T x) ∂source) := by
  have he : (fun x => ∫ z, lossAt T h (x,z) ∂noise) =ᵐ[source] fun x => cost h x (T x) :=
    hr.mono fun x hx => (noise_identity (x:=x) hx).2
  have hi : Integrable (lossAt T h) (source.prod noise) := by
    apply (integrable_prod_iff (loss_measurable ht hh).aestronglyMeasurable).mpr
    refine ⟨hr.mono fun x hx => (noise_identity (x:=x) hx).1,?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (loss_nonneg _ _ _)]
    exact hc.congr he.symm
  unfold J
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (loss_nonneg T h)),
    integral_prod _ hi,integral_congr_ae he]

theorem finite_cost (hs : Measurable S) (hg : Estimator g) (hb : J S g < ∞) :
    Integrable (fun x => cost g x (S x)) source := by
  have hi : Integrable (lossAt S g) (source.prod noise) :=
    ⟨(loss_measurable hs hg.1).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (loss_nonneg S g))).mpr hb⟩
  exact hi.integral_prod_left.congr (Filter.Eventually.of_forall fun x =>
    (noise_identity (x:=x) (hg.int_risk (S x))).2)

theorem Minimizes.optimal (ht : Minimizes S g) (hs : Measurable S)
    (hg : Estimator g) (hb : J S g < ∞) : Force.Optimal S g := by
  have hi := finite_cost hs hg hb
  refine ⟨hi,?_⟩
  intro T h hT hh hr hc
  have hv := ht T h hT hh
  rw [evaluate hs hg.1 (Filter.Eventually.of_forall fun _ => hg.int_risk _) hi,
    evaluate hT hh hr hc] at hv
  have hn : 0 ≤ ∫ x, cost h x (T x) ∂source :=
    integral_nonneg fun x => add_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg (T x-x))) (risk_nonneg h (T x))
  exact (ENNReal.ofReal_le_ofReal_iff hn).mp hv

#print axioms evaluate
#print axioms finite_cost
#print axioms Minimizes.optimal
end AppendixD
