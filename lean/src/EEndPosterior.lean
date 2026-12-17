import DOverlap
import ATailDCT

/-! Bounds on the posterior displacement of a bounded centred action. -/
noncomputable section
namespace AppendixE.End
open MeasureTheory Real Set AppendixA AppendixD.Bayes AppendixD.Overlap
set_option maxHeartbeats 1600000

def slopeCap (R v : ℝ) := R/2 + (exp (R*max v 0)-1)/R

theorem slopeCap_nonneg {R : ℝ} (hr : 0 < R) (v : ℝ) : 0 ≤ slopeCap R v := by
  have h : 0 ≤ R*max v 0 := mul_nonneg hr.le (le_max_right _ _)
  unfold slopeCap
  exact add_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr h)) hr.le)

private theorem slope_exp {R u : ℝ} (hr : 0 < R) (hu : |u| ≤ R) (v : ℝ) :
    u * exp (v*u-u^2/2) ≤ u + u^2*slopeCap R v := by
  obtain ⟨hl,hh⟩ := abs_le.mp hu
  rcases le_total 0 u with hp|hp
  · have h₁ := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (R*max v 0))
      (sub_nonneg.mpr ((div_le_one hr).mpr hh)) (div_nonneg hp hr.le) (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,
      show u/R*(R*max v 0) = max v 0*u by field_simp,exp_zero] at h₁
    apply le_trans (mul_le_mul_of_nonneg_left
      ((exp_le_exp.mpr ((sub_le_self _ (by positivity : 0 ≤ u^2/2)).trans
        (mul_le_mul_of_nonneg_right (le_max_left v 0) hp))).trans h₁) hp)
    unfold slopeCap
    field_simp
    nlinarith only [sq_nonneg (u*R)]
  have ha := mul_le_mul_of_nonpos_left (add_one_le_exp (v*u-u^2/2)) hp
  have hv : v ≤ max v 0 := le_max_left _ _
  have hx : v*u^2 ≤ u^2*((exp (R*max v 0)-1)/R) := by
    rw [mul_comm v]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg u)
    rw [le_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left hv hr.le, add_one_le_exp (R*max v 0)]
  unfold slopeCap
  linarith only [ha,hx,mul_nonneg (sq_nonneg u) (show 0 ≤ u+R by linarith)]

structure Centered (μ : Measure ℝ) (S : ℝ → ℝ) (R ν : ℝ) : Prop where
  mass : 0 < μ univ
  measurable : Measurable S
  radius : 0 < R
  nonneg : 0 ≤ ν
  bound : ∀ᵐ x ∂μ, |S x| ≤ R
  zero : ∫ x, S x ∂μ = 0
  var : ∫ x, S x^2 ∂μ ≤ μ.real univ * ν

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ → ℝ} {R ν : ℝ}

theorem Centered.int (h : Centered μ S R ν) : Integrable S μ :=
  (integrable_const R).mono' h.measurable.aestronglyMeasurable
    (h.bound.mono fun _ hx => by rwa [Real.norm_eq_abs])

theorem Centered.int2 (h : Centered μ S R ν) : Integrable (fun x => S x^2) μ := by
  apply (integrable_const (R^2)).mono' (h.measurable.pow_const 2).aestronglyMeasurable
  filter_upwards [h.bound] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (hx.trans (le_abs_self _))

theorem phi_ratio (v u : ℝ) : phi (v-u) = phi v * exp (v*u-u^2/2) := by
  unfold phi
  rw [div_mul_eq_mul_div,←exp_add]
  ring_nf

theorem Centered.lower (h : Centered μ S R ν) (v : ℝ) :
    μ.real univ * exp (-ν/2) * phi v ≤ den μ S v := by
  let C := exp (-ν/2)*phi v
  have hc : 0 < C := mul_pos (exp_pos _) (phi_pos _)
  have hi : Integrable (fun x => v*S x - S x^2/2 + (ν/2+1)) μ :=
    ((h.int.const_mul _).sub (h.int2.div_const _)).add (integrable_const _)
  have hf (x : ℝ) : (v*S x-S x^2/2+(ν/2+1))*C ≤ lk S v x := by
    rw [lk,phi_ratio]
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (v*S x-S x^2/2+ν/2)) hc.le
    rw [show exp (v*S x-S x^2/2+ν/2)*C = phi v*exp (v*S x-S x^2/2) by
      unfold C; rw [← mul_assoc,←exp_add]; ring_nf] at ht
    rw [←add_assoc]
    exact ht
  refine le_trans ?_ (integral_mono (hi.mul_const _) (lk_int h.measurable v) hf)
  rw [integral_mul_const,integral_add (show Integrable (fun x => v*S x - S x^2/2) μ from (h.int.const_mul v).sub (h.int2.div_const 2))
    (integrable_const _),integral_sub (h.int.const_mul _) (h.int2.div_const _),
    integral_const_mul,h.zero,integral_div,integral_const,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.var]) hc.le

theorem Centered.posterior_shift (h : Centered μ S R ν) (v : ℝ) :
    mean μ S v ≤ ν * exp (ν/2) * slopeCap R v := by
  have hp := phi_pos v
  have hr := slopeCap_nonneg h.radius v
  have hu := h.nonneg
  have hf : ∀ᵐ x ∂μ, S x * lk S v x ≤ (S x+S x^2*slopeCap R v)*phi v := by
    filter_upwards [h.bound] with x hx
    rw [lk,phi_ratio,mul_comm (phi v),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (slope_exp h.radius hx v) hp.le
  rw [← mul_le_mul_iff_left₀ (pos h.mass h.measurable v),mean_mul h.mass h.measurable]
  have hi : Integrable (fun x => S x+S x^2*slopeCap R v) μ := h.int.add (h.int2.mul_const (slopeCap R v))
  refine (integral_mono_ae (first_int h.measurable v) (hi.mul_const _) hf).trans ?_
  rw [integral_mul_const,integral_add h.int (h.int2.mul_const _),h.zero,zero_add,integral_mul_const]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.var hr) hp.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.lower v) (by positivity))
  rw [neg_div,exp_neg]
  exact le_of_eq (by field_simp)

#print axioms Centered.lower
#print axioms Centered.posterior_shift
end AppendixE.End
