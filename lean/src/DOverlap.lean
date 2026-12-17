import DOverlapTangent
import DOverlapBeta

/-! Overlap for ordered fitted means and ordered restricted action laws. The laws may be written as
pushforwards of arbitrary finite state measures by the two sender policies.
The conclusion in particular applies to the identity policies on action space. -/
noncomputable section
namespace AppendixD.Overlap
open MeasureTheory Set Real AppendixA Bayes
set_option maxHeartbeats 1800000

def charge (μ ν : Measure ℝ) (S T : ℝ → ℝ) (y : ℝ) :=
  (mean ν T y-mean μ S y)^2 * (den μ S y * den ν T y / (den μ S y+den ν T y))

def penalty (μ ν : Measure ℝ) (S T : ℝ → ℝ) := ∫ y, charge μ ν S T y

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {S T : ℝ → ℝ}

theorem den_meas (hm : 0 < μ univ) (hs : Measurable S) : Measurable (den μ S) :=
  (continuous_iff_continuousAt.mpr fun y => (score hm hs y).continuousAt).measurable

theorem mean_meas (hm : 0 < μ univ) (hs : Measurable S) : Measurable (mean μ S) := by
  apply Measurable.div _ (den_meas hm hs)
  have hh : Measurable (fun p : ℝ × ℝ => S p.2 * lk S p.1 p.2) := by
    unfold lk phi
    fun_prop
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

/-- Ordered fitted means suffice, including for overlapping supports. -/
theorem ordered_means
    (hm : 0 < μ univ) (hn : 0 < ν univ) (hs : Measurable S) (ht : Measurable T)
    (ho : ∀ y, mean μ S y ≤ mean ν T y)
    {a d : ℝ} (ha : 0 < a) (hu : a < 1) (hd : 0 < d)
    (hl : Integrable (fun x => exp (kappa a (1-a) d/a*(S x-0))) μ)
    (hr : Integrable (fun x => exp (-kappa a (1-a) d/(1-a)*(T x-d))) ν) :
    Integrable (charge μ ν S T) volume ∧
    penalty μ ν S T ≤ π*d*phi 0/sin (π*a)*exp (-(a*(1-a)*d^2)/2)*
      (moment μ S (kappa a (1-a) d/a) 0 ^ a*
       moment ν T (-kappa a (1-a) d/(1-a)) d ^ (1-a)) := by
  let p := den μ S
  let q := den ν T
  let D (y : ℝ) := mean ν T y - mean μ S y
  let u (y : ℝ) := q y / (p y + q y)
  let v (y : ℝ) := D y * (u y*(1-u y))
  have hp (y : ℝ) : 0 < p y := pos hm hs y
  have hq (y : ℝ) : 0 < q y := pos hn ht y
  have hD (y : ℝ) : 0 ≤ D y := sub_nonneg.mpr (ho y)
  have hu' (y : ℝ) : u y ∈ Ioo 0 1 :=
    ⟨div_pos (hq y) (add_pos (hp y) (hq y)),
      (div_lt_one (add_pos (hp y) (hq y))).mpr (lt_add_of_pos_left _ (hp y))⟩
  have hv (y : ℝ) : 0 ≤ v y :=
    mul_nonneg (hD y) (mul_nonneg (hu' y).1.le (sub_nonneg.mpr (hu' y).2.le))
  have hdv (y : ℝ) : HasDerivAt u (v y) y := by
    have hz : 0 < den μ S y + den ν T y := add_pos (hp y) (hq y)
    have hh := (score hn ht y).div ((score hm hs y).add (score hn ht y)) hz.ne'
    convert hh using 1 <;> try rfl
    dsimp [v,u,D,p,q]
    field_simp
    ring
  obtain ⟨hi,hi'⟩ := beta_change ha hu hdv hv hu'
  let C := d*phi 0*exp (-(a*(1-a)*d^2)/2)*
    (moment μ S (kappa a (1-a) d/a) 0 ^ a*
     moment ν T (-kappa a (1-a) d/(1-a)) d ^ (1-a))
  have hC : 0 ≤ C := by
    have hN (μ₀ : Measure ℝ) (f : ℝ → ℝ) (k z : ℝ) : 0 ≤ moment μ₀ f k z :=
      integral_nonneg fun _ => (exp_pos _).le
    exact mul_nonneg (by unfold phi; positivity)
      (mul_nonneg (rpow_nonneg (hN _ _ _ _) _) (rpow_nonneg (hN _ _ _ _) _))
  have hj (y : ℝ) : charge μ ν S T y ≤ C*(v y*density a (u y)) := by
    have hh := weighted hm hn hs ht ha (sub_pos.mpr hu) (add_sub_cancel _ _) hd hl hr y
    have hden : 0 ≤ density a (u y) :=
      mul_nonneg (rpow_nonneg (hu' y).1.le _) (rpow_nonneg (sub_nonneg.mpr (hu' y).2.le) _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (mul_nonneg (hv y) hden))
    change D y ^ 2 * (p y*q y/(p y+q y)) ≤ D y*(p y^a*q y^(1-a))*(v y*density a (u y))
    rw [← split (a:=a) (hp y) (hq y)]
    unfold v u
    exact le_of_eq (by ring)
  have hcmeas : Measurable (charge μ ν S T) :=
    (((mean_meas hn ht).sub (mean_meas hm hs)).pow_const 2).mul
      (((den_meas hm hs).mul (den_meas hn ht)).div ((den_meas hm hs).add (den_meas hn ht)))
  have hc : Integrable (charge μ ν S T) volume := by
    apply (hi.const_mul C).mono_nonneg hcmeas.aestronglyMeasurable _
      (Filter.Eventually.of_forall hj)
    exact Filter.Eventually.of_forall fun y => mul_nonneg (sq_nonneg _)
      (div_nonneg (mul_nonneg (hp y).le (hq y).le) (add_nonneg (hp y).le (hq y).le))
  refine ⟨hc,(integral_mono hc (hi.const_mul C) hj).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hi' hC).trans ?_
  unfold C
  exact le_of_eq (by ring)

/-- Ordered supports imply ordered fitted means at every observation. -/
theorem ordered {c : ℝ}
    (hm : 0 < μ univ) (hn : 0 < ν univ) (hs : Measurable S) (ht : Measurable T)
    (hs' : ∀ᵐ x ∂μ, S x ≤ c) (ht' : ∀ᵐ x ∂ν, c ≤ T x)
    {a d : ℝ} (ha : 0 < a) (hu : a < 1) (hd : 0 < d)
    (hl : Integrable (fun x => exp (kappa a (1-a) d/a*(S x-0))) μ)
    (hr : Integrable (fun x => exp (-kappa a (1-a) d/(1-a)*(T x-d))) ν) :
    Integrable (charge μ ν S T) volume ∧
    penalty μ ν S T ≤ π*d*phi 0/sin (π*a)*exp (-(a*(1-a)*d^2)/2)*
      (moment μ S (kappa a (1-a) d/a) 0 ^ a*
       moment ν T (-kappa a (1-a) d/(1-a)) d ^ (1-a)) :=
  ordered_means hm hn hs ht
    (fun y => (mean_le hm hs hs' y).trans (le_mean hn ht ht' y)) ha hu hd hl hr

#print axioms ordered
end AppendixD.Overlap
