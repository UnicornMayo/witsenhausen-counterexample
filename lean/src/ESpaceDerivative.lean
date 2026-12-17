import DResponse
import DForceSource

/-! The signed translation derivative for the true, fitted Gaussian
channel. Integration by parts is justified before the Fubini step. -/
noncomputable section
namespace AppendixE.Space
open AppendixA AppendixD Bayes Force Real Set MeasureTheory ProbabilityTheory Filter Topology
set_option maxHeartbeats 2200000
variable {S g : ℝ → ℝ} {s x z C : ℝ}

def trans (S g : ℝ → ℝ) (s y : ℝ) :=
  (s-g y)*(variance source S g y-1)*phi (y-s)

theorem growth (h : Response S g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s z, |err g s z| ≤ C*(1+s^2)*(1+z^2) ∧
      |variance source S g (s+z)-1| ≤ C*(1+s^2)*(1+z^2) := by
  obtain ⟨k,hk,hg⟩ := h.fit.regular.growth
  have hf : g = fit source S := funext h.fit.mean
  obtain ⟨b,hb,hv⟩ := variance_growth (ν:=source) h.fit.measurable
  rw [← hf] at hv
  refine ⟨2*k+2*b+2,by positivity,fun s z => ?_⟩
  have hu : 1+|s+z| ≤ 2*(1+s^2)*(1+z^2) := by
    nlinarith only [abs_add_le s z,sq_abs s,sq_abs z,sq_nonneg (|s|-1/2),
      sq_nonneg (|z|-1/2),sq_nonneg (s*z),sq_nonneg s,sq_nonneg z]
  have hw : 1+(s+z)^2 ≤ 2*(1+s^2)*(1+z^2) := by
    nlinarith only [sq_nonneg (s-z),sq_nonneg (s*z)]
  have hp : 0 ≤ (1+s^2)*(1+z^2) := by positivity
  have h₁ : |s| ≤ (1+s^2)*(1+z^2) := by
    nlinarith only [sq_abs s,sq_nonneg (|s|-1/2),sq_nonneg z,sq_nonneg (s*z)]
  constructor
  · unfold err
    linarith only [abs_sub (g (s+z)) s,hg (s+z),mul_le_mul_of_nonneg_left hu hk,h₁,
      mul_nonneg hb hp,hp]
  rw [abs_le]
  constructor <;> linarith only [var_nonneg source S g (s+z),hv (s+z),mul_le_mul_of_nonneg_left hw hb,
    mul_nonneg hk hp,sq_nonneg s,sq_nonneg z,sq_nonneg (s*z)]

theorem trans_envelope
    (hc : ∀ s z, |err g s z| ≤ C*(1+s^2)*(1+z^2) ∧
      |variance source S g (s+z)-1| ≤ C*(1+s^2)*(1+z^2)) (s z : ℝ) :
    ‖trans S g s (s+z)‖ ≤ envelope ((C*(1+s^2))^2) z := by
  unfold trans envelope
  rw [add_sub_cancel_left,Real.norm_eq_abs,abs_mul,abs_mul,abs_sub_comm s,
    abs_of_pos (phi_pos z),←mul_pow]
  rw [sq (C*(1+s^2)*(1+z^2))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hc s z).1 (hc s z).2
    (abs_nonneg _) ((abs_nonneg _).trans (hc s z).1)) (phi_pos z).le

theorem trans_int (h : Response S g) (s : ℝ) :
    Integrable (fun z => trans S g s (s+z)) volume := by
  obtain ⟨C,hp,hc⟩ := growth h
  have hm := h.fit.regular.measurable
  have hv := h.fit.var_measurable
  exact (env_integrable ((C*(1+s^2))^2)).mono' (by unfold trans phi; fun_prop)
    (Eventually.of_forall (trans_envelope hc s))

theorem slope_formula (h : Response S g) (s : ℝ) :
    AppendixA.slope g s = -2*(∫ y, trans S g s y) := by
  have hd (z : ℝ) : HasDerivAt (fun z => (err g s z)^2)
      (2 * err g s z * variance source S g (s+z)) z := by
    have hi : HasDerivAt (err g s) (variance source S g (s+z)) z :=
      (((h.fit.score _).comp z ((hasDerivAt_id' z).const_add s)).sub_const s).congr_deriv
        (by simp only [mul_one])
    exact (hi.pow 2).congr_deriv (by simp)
  let f := fun z => (err g s z)^2 * phi z
  let df := fun z => -2*trans S g s (s+z)-slopeAt g s z
  have hd' (z : ℝ) : HasDerivAt f (df z) z := by
    exact ((hd z).mul (Free.dphi z)).congr_deriv (by
      unfold df trans slopeAt err
      rw [add_sub_cancel_left]
      ring)
  have hi := ((trans_int h s).const_mul (-2:ℝ)).sub (h.fit.regular.int_slope s)
  obtain ⟨K,hk,hb⟩ := h.fit.regular.err_sq s
  have ht : Tendsto f (cocompact ℝ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (env_vanish K)
    refine Eventually.of_forall fun z => ?_
    unfold f envelope
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (phi_pos z).le)]
    apply mul_le_mul_of_nonneg_right _ (phi_pos z).le
    exact (hb _).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg z,sq_nonneg (z^2)]) hk)
  have ha := integral_of_hasDerivAt_of_tendsto hd' hi
    (ht.mono_left atBot_le_cocompact) (ht.mono_left atTop_le_cocompact)
  unfold df at ha
  rw [integral_sub ((trans_int h s).const_mul _) (h.fit.regular.int_slope s),
    integral_const_mul,integral_add_left_eq_self] at ha
  unfold AppendixA.slope
  linarith only [ha]

theorem first (h : Response S g) (x : ℝ) :
    0.04*(S x-x) = ∫ y, trans S g (S x) y := by
  linarith only [(h.best x).first h.fit.regular,slope_formula h (S x)]

#print axioms slope_formula
#print axioms first
end AppendixE.Space
