import DSlopePrice
import ADeriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ConditionalProbability

/-! The upstream identities for the Gaussian fitted estimator. They are
independent of the sender branch, its width and the separation assumptions. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA
set_option maxHeartbeats 1500000

abbrev source : Measure ℝ := gaussianReal 0 25
abbrev noise : Measure ℝ := gaussianReal 0 1
def group (L U : ℝ) := ProbabilityTheory.cond source (Icc L U)
def lk (S : ℝ → ℝ) (y x : ℝ) := phi (y-S x)
def den (ν : Measure ℝ) (S : ℝ → ℝ) (y : ℝ) := ∫ x, lk S y x ∂ν
def posterior (ν : Measure ℝ) (S : ℝ → ℝ) (y : ℝ) : Measure ℝ :=
  ν.withDensity (fun x => ENNReal.ofReal (lk S y x / den ν S y))
def variance (ν : Measure ℝ) (S g : ℝ → ℝ) (y : ℝ) :=
  ∫ x, (S x - g y)^2 ∂posterior ν S y
def kernel (ν : Measure ℝ) (S : ℝ → ℝ) (s z T : ℝ) :=
  ∫ x, (S x-s)*(S x-s-T) ∂posterior ν S (s+z)
def combo (ν : Measure ℝ) (S : ℝ → ℝ) (s z : ℝ) := kernel ν S s z (Slope.D z)
def n (ν : Measure ℝ) (S g : ℝ → ℝ) (s : ℝ) :=
  ∫ z, variance ν S g (s+z) ∂noise

/-- Section 2 hypotheses. The first kernel equation is j=0. The second
combines j=2 and 1.25 times j=0, using the tilted probability measure with
density (4/5)(z²+1/4)φ(z). -/
structure Fitted (ν : Measure ℝ) (S g : ℝ → ℝ) : Prop where
  measurable : Measurable S
  regular : Estimator g
  mean (y : ℝ) : g y = ∫ x, S x ∂posterior ν S y
  score (y : ℝ) : HasDerivAt g (variance ν S g y) y
  var_measurable : Measurable (variance ν S g)
  integrable_moment (y c T : ℝ) :
    Integrable (fun x => (S x-c)*(S x-c-T)) (posterior ν S y)
  kernel_zero (s : ℝ) : risk g s = ∫ z, kernel ν S s z z ∂noise
  kernel_combined (s : ℝ) : curve g s + 1.25*risk g s =
    2 + (5/4)*(∫ z, combo ν S s z ∂NormalTail.μ)
  integrable_combo (s : ℝ) : Integrable (combo ν S s) NormalTail.μ

variable {ν : Measure ℝ} {S g : ℝ → ℝ} {y : ℝ}
theorem lk_pos (S : ℝ → ℝ) (y x : ℝ) : 0 < lk S y x := phi_pos _
theorem lk_meas (hs : Measurable S) (y : ℝ) : Measurable (lk S y) := by
  unfold lk phi
  fun_prop
theorem lk_int [IsFiniteMeasure ν] (hs : Measurable S) (y : ℝ) : Integrable (lk S y) ν := by
  apply (integrable_const (1 / √(2*π))).mono' (lk_meas hs y).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (lk_pos S y x).le]
  unfold lk phi
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by nlinarith)) (sqrt_nonneg _)

theorem den_pos [IsProbabilityMeasure ν] (hs : Measurable S) (y : ℝ) : 0 < den ν S y := by
  rw [den,integral_pos_iff_support_of_nonneg (fun x => (lk_pos S y x).le) (lk_int hs y),
    Function.support_eq_univ (fun x => (lk_pos S y x).ne'),measure_univ]
  norm_num

theorem posterior_ac (ν : Measure ℝ) (S : ℝ → ℝ) (y : ℝ) : posterior ν S y ≪ ν :=
  withDensity_absolutelyContinuous _ _

section
variable [IsProbabilityMeasure ν]

theorem posterior_integral (hs : Measurable S) (y : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂posterior ν S y) = (∫ x, lk S y x*f x ∂ν)/den ν S y := by
  unfold posterior
  rw [integral_withDensity_eq_integral_toReal_smul
    ((lk_meas hs y).div_const _).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),← integral_div]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (lk_pos _ _ _).le (den_pos hs y).le),smul_eq_mul]
  ring

theorem post_prob (hs : Measurable S) (y : ℝ) : IsProbabilityMeasure (posterior ν S y) := by
  have h := posterior_integral (ν:=ν) hs y (fun _ => 1)
  simp only [mul_one,integral_const,smul_eq_mul] at h
  change (posterior ν S y).real univ = den ν S y / den ν S y at h
  rw [div_self (den_pos hs y).ne',measureReal_def] at h
  constructor
  rw [← ENNReal.toReal_eq_one_iff]
  exact h

theorem weighted_int (hs : Measurable S) (y : ℝ) {f : ℝ → ℝ}
    (hi : Integrable f (posterior ν S y)) :
    Integrable (fun x => lk S y x*f x) ν := by
  have h := (integrable_withDensity_iff_integrable_smul'
    ((lk_meas hs y).div_const _).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hi
  apply (h.const_mul (den ν S y)).congr
  refine Filter.Eventually.of_forall fun x => ?_
  have hp : 0 < den ν S y := den_pos hs y
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (lk_pos _ _ _).le hp.le),smul_eq_mul]
  field_simp

end
end AppendixD.Bayes
