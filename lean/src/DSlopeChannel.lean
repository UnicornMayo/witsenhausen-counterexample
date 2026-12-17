import DSlopeMoments

/-! Differentiation of the observation density and its first score.
Both derivatives are uniformly bounded against any probability law. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA Filter Topology
set_option maxHeartbeats 1600000

def fit (ν : Measure ℝ) (S : ℝ → ℝ) (y : ℝ) := ∫ x, S x ∂posterior ν S y
def signal (S : ℝ → ℝ) (y x : ℝ) := lk S y x*(S x-y)
def signalD (S : ℝ → ℝ) (y x : ℝ) := lk S y x*((S x-y)^2-1)
def numerator (ν : Measure ℝ) (S : ℝ → ℝ) (y : ℝ) := ∫ x, signal S y x ∂ν

theorem phi_at_zero : phi 0 ≤ 1 := by
  unfold phi
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_div,exp_zero]
  rw [div_le_iff₀ (by positivity),one_mul]
  exact le_sqrt (by norm_num) (by positivity) |>.mpr (by linarith [pi_gt_three])

theorem phi_shift (u : ℝ) : phi u = phi 0*exp (-(u^2)/2) := by
  unfold phi
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_div,exp_zero]
  ring

lemma phi_weight (u : ℝ) : phi u*(1+u^2/2) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (u^2/2)) (phi_pos u).le
  have he : phi u*exp (u^2/2) = phi 0 := by
    rw [phi_shift,mul_assoc,← exp_add,show -(u^2)/2+u^2/2=0 by ring,exp_zero,mul_one]
  rw [he] at h
  linarith only [h,phi_at_zero]

lemma lk_weight (S : ℝ → ℝ) (y x : ℝ) : lk S y x*(1+(S x-y)^2/2) ≤ 1 := by
  rw [lk,← neg_sq (S x-y),neg_sub]
  exact phi_weight _

lemma signal_bound (S : ℝ → ℝ) (y x : ℝ) :
    ‖signal S y x‖ ≤ 1 ∧ ‖signalD S y x‖ ≤ 2 := by
  simp only [signal,signalD,Real.norm_eq_abs,abs_le]
  have h := lk_weight S y x
  have hp := (lk_pos S y x).le
  constructor
  · constructor <;> linarith only [h,hp,mul_nonneg hp (sq_nonneg (S x-y-1)),
      mul_nonneg hp (sq_nonneg (S x-y+1))]
  · constructor <;> linarith only [h,hp,mul_nonneg hp (sq_nonneg (S x-y))]

theorem lk_diff (S : ℝ → ℝ) (y x : ℝ) :
    HasDerivAt (fun t => lk S t x) (signal S y x) y := by
  exact ((Free.dphi (y-S x)).comp y ((hasDerivAt_id' y).sub_const (S x))).congr_deriv
    (by unfold signal lk; ring)
theorem signal_diff (S : ℝ → ℝ) (y x : ℝ) :
    HasDerivAt (fun t => signal S t x) (signalD S y x) y := by
  exact ((lk_diff S y x).mul ((hasDerivAt_id' y).const_sub (S x))).congr_deriv
    (by unfold signalD signal; ring)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : ℝ → ℝ}

theorem signal_int (hs : Measurable S) (y : ℝ) : Integrable (signal S y) ν :=
  (integrable_const 1).mono' (by unfold signal lk phi; fun_prop)
    (Eventually.of_forall fun x => (signal_bound S y x).1)

theorem den_diff (hs : Measurable S) (y : ℝ) :
    HasDerivAt (den ν S) (numerator ν S y) y := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=lk S) (F':=signal S)
    (Filter.univ_mem (f:=𝓝 y))
    (Eventually.of_forall fun t => (lk_meas hs t).aestronglyMeasurable) (lk_int hs _)
    (signal_int hs _).aestronglyMeasurable
    (Eventually.of_forall fun x t _ => (signal_bound S t x).1)
    (integrable_const (μ:=ν) 1) (Eventually.of_forall fun x t _ => lk_diff _ _ _)).2

theorem num_diff (hs : Measurable S) (y : ℝ) :
    Integrable (signalD S y) ν ∧ HasDerivAt (numerator ν S) (∫ x, signalD S y x ∂ν) y := by
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=signal S) (F':=signalD S)
    (Filter.univ_mem (f:=𝓝 y))
    (Eventually.of_forall fun _ => (signal_int hs _).aestronglyMeasurable) (signal_int hs _)
    (by unfold signalD lk phi; fun_prop)
    (Eventually.of_forall fun x t _ => (signal_bound S t x).2)
    (integrable_const (μ:=ν) 2) (Eventually.of_forall fun x t _ => signal_diff _ _ _)

theorem weighted_post {f : ℝ → ℝ} (hs : Measurable S) (y : ℝ)
    (hi : Integrable (fun x => lk S y x*f x) ν) :
    Integrable f (posterior ν S y) := by
  unfold posterior
  apply (integrable_withDensity_iff_integrable_smul'
    ((lk_meas hs y).div_const _).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  apply (hi.div_const (den ν S y)).congr
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (lk_pos _ _ _).le (den_pos hs y).le),smul_eq_mul]
  ring

theorem post_1 (hs : Measurable S) (y : ℝ) :
    Integrable S (posterior ν S y) := by
  let _ := post_prob (ν:=ν) hs y
  have hi := weighted_post (ν:=ν) (f:=fun x => S x-y) hs y (signal_int hs y)
  exact (hi.add (integrable_const y)).congr (Eventually.of_forall fun x => sub_add_cancel (S x) y)

theorem shifted_int (hs : Measurable S) (y : ℝ) :
    Integrable (fun x => lk S y x*(S x-y)^2) ν := by
  apply ((num_diff hs y).1.add (lk_int hs y)).congr
  exact Eventually.of_forall fun x => by simp only [Pi.add_apply,signalD]; ring

theorem post_2 (hs : Measurable S) (y c : ℝ) :
    Integrable (fun x => (S x-c)^2) (posterior ν S y) := by
  let _ := post_prob (ν:=ν) hs y
  have hi := weighted_post (ν:=ν) (f:=fun x => (S x-y)^2) hs y (shifted_int hs y)
  apply ((hi.add ((post_1 hs _).const_mul (2*(y-c)))).add (integrable_const (c^2-y^2))).congr
  exact Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring

theorem post_product (hs : Measurable S) (y c T : ℝ) :
    Integrable (fun x => (S x-c)*(S x-c-T)) (posterior ν S y) := by
  let _ := post_prob (ν:=ν) hs y
  apply ((post_2 hs y c).sub (((post_1 hs y).sub (integrable_const c)).const_mul T)).congr
  exact Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring

theorem posterior_square (hs : Measurable S) (y c : ℝ) :
    (∫ x, (S x-c)^2 ∂posterior ν S y) =
      variance ν S (fit ν S) y + (fit ν S y-c)^2 := by
  let _ := post_prob (ν:=ν) hs y
  let m := fit ν S y
  have hi : Integrable S (posterior ν S y) := post_1 hs y
  have hx : Integrable (fun x => (S x-m)^2) (posterior ν S y) := post_2 hs y m
  have hz : Integrable (fun x => S x-m) (posterior ν S y) := hi.sub (integrable_const _)
  have hh : Integrable (fun x => (S x-m)^2 + 2*(m-c)*(S x-m)) (posterior ν S y) :=
    hx.add (hz.const_mul _)
  have e : (fun x => (S x-c)^2) =
      fun x => (S x-m)^2+2*(m-c)*(S x-m)+(m-c)^2 := by ext x; ring
  rw [e,integral_add hh (integrable_const _),integral_add hx (hz.const_mul _),
    integral_const_mul,integral_sub hi (integrable_const _),integral_const,integral_const,
    probReal_univ,one_smul,one_smul]
  unfold m variance fit
  ring

#print axioms posterior_square
end AppendixD.Bayes
