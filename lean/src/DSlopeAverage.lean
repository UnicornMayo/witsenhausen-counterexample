import DSlopeTilt
import DSlopeCancellation

/-! Conditional squared errors averaged over the Gaussian channel. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA
set_option maxHeartbeats 2000000
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {S g : ℝ → ℝ} {a b s : ℝ}

lemma noise_channel (S : ℝ → ℝ) (x : ℝ) :
    (∫ y, lk S y x) = 1 := by
  unfold lk
  simp only [sub_eq_add_neg]
  rw [integral_add_right_eq_self,phi_integral]

lemma noise_channel_int (S : ℝ → ℝ) (x : ℝ) :
    Integrable (fun y => lk S y x) volume := by
  simpa only [lk,sub_eq_add_neg] using Tail.int_phi.comp_add_right (-S x)

omit [IsProbabilityMeasure ν] in
lemma weighted_joint {f : ℝ → ℝ} (hs : Measurable S) (hf : Measurable f)
    (hi : Integrable f ν) :
    Integrable (Function.uncurry fun x y => lk S y x*f x) (ν.prod volume) := by
  apply (integrable_prod_iff (by unfold Function.uncurry lk phi; fun_prop)).mpr
  refine ⟨Filter.Eventually.of_forall fun x => (noise_channel_int S x).mul_const (f x),?_⟩
  apply hi.norm.congr
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Function.uncurry,norm_mul,Real.norm_of_nonneg (lk_pos _ _ _).le,
    integral_mul_const,noise_channel,one_mul]

lemma variance_joint (hf : Fitted ν S g) (h : Band ν S a b) :
    Integrable (Function.uncurry fun x y => lk S y x*variance ν S g y) (ν.prod volume) := by
  have hs := hf.measurable
  have hm := hf.var_measurable
  have hi := weighted_joint hs measurable_const (integrable_const (μ:=ν) ((b-a)^2/4))
  apply hi.mono_nonneg (by unfold Function.uncurry lk phi; fun_prop)
  · exact Filter.Eventually.of_forall fun _ => mul_nonneg (lk_pos _ _ _).le (var_nonneg _ _ _ _)
  · exact Filter.Eventually.of_forall fun _ => mul_le_mul_of_nonneg_left (hf.var_le h _)
      (lk_pos _ _ _).le

omit [IsProbabilityMeasure ν] in
theorem n_channel (ν : Measure ℝ) (S g : ℝ → ℝ) (s : ℝ) :
    n ν S g s = ∫ y, phi (y-s)*variance ν S g y := by
  rw [n,noise_int,← integral_add_left_eq_self (fun y => phi (y-s)*variance ν S g y) s]
  simp only [add_sub_cancel_left,mul_comm]

theorem avg_variance (hf : Fitted ν S g) (h : Band ν S a b) (c : ℝ) :
    (∫ x, n ν S g (S x) ∂ν) ≤ ∫ x, (S x-c)^2 ∂ν := by
  have hv := variance_joint hf h
  have hc : Integrable (fun x => (S x-c)^2) ν :=
    h.int (f:=fun u => (u-c)^2) (by fun_prop)
  have hi := weighted_joint hf.measurable (hf.measurable.sub_const c |>.pow_const 2) hc
  have he : (∫ x, (S x-c)^2 ∂ν) = ∫ x, (∫ y, lk S y x*(S x-c)^2) ∂ν := by
    simp only [integral_mul_const,noise_channel,one_mul]
  rw [he,integral_integral_swap hi]
  simp_rw [n_channel]
  change (∫ x, (∫ y, lk S y x*variance ν S g y) ∂ν) ≤ _
  rw [integral_integral_swap hv]
  apply integral_mono hv.integral_prod_right hi.integral_prod_right
  intro y
  simp only [Function.uncurry]
  have hp : 0 < den ν S y := den_pos hf.measurable y
  have hw := hf.square h y c
  rw [posterior_integral hf.measurable] at hw
  have hg := (le_div_iff₀ hp).mp (show variance ν S g y ≤
      (∫ x, lk S y x*(S x-c)^2 ∂ν)/den ν S y by rw [hw]; exact le_add_of_nonneg_right (sq_nonneg _))
  rw [integral_mul_const,mul_comm]
  exact hg

theorem n_bound (hf : Fitted ν S g) (h : Band ν S a b) (hs : s ∈ Icc a b) (c : ℝ) :
    n ν S g s ≤ exp ((b-a)^2)*(∫ x, (S x-c)^2 ∂ν) := by
  have hi : Integrable (fun x => n ν S g (S x)) ν := by
    simp_rw [n_channel]
    exact (variance_joint hf h).integral_prod_left
  have ho : ∀ᵐ x ∂ν, n ν S g s ≤ exp ((b-a)^2)*n ν S g (S x) := by
    filter_upwards [h.support] with x hx
    unfold n
    rw [← integral_const_mul]
    apply integral_mono (hf.var_int h _) ((hf.var_int h _).const_mul _)
    intro z
    apply hf.var_tilt h
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hs.1,hs.2]
  have hr := integral_mono_ae (integrable_const _) (hi.const_mul _) ho
  rw [integral_const_mul,integral_const,probReal_univ,one_smul] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (avg_variance hf h c) (exp_pos _).le)

#print axioms n_bound
end AppendixD.Bayes
