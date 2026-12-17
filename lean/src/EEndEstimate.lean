import XBinaryTail

/-! E.4. A single posterior estimate for any certified lower bound on the
Gaussian CDF gives the numerical terminal estimate as a corollary. -/
noncomputable section
namespace AppendixE.End
open MeasureTheory Real Set AppendixA AppendixD.Bayes AppendixD.Overlap
set_option maxHeartbeats 1600000

variable {t L R ν : ℝ}

def allowance (t L R ν : ℝ) :=
  ν*exp (ν/2)*(R/2+(exp (R*(t/2+L/t))-0.96)/R)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ → ℝ}

theorem Centered.meanAbs (h : Centered μ S R ν) (v : ℝ) : |mean μ S v| ≤ R :=
  abs_le.mpr ⟨le_mean h.mass h.measurable (h.bound.mono fun _ hx => (abs_le.mp hx).1) v,
    mean_le h.mass h.measurable (h.bound.mono fun _ hx => (abs_le.mp hx).2) v⟩

theorem Centered.intMW (h : Centered μ S R ν) (t L : ℝ) :
    Integrable (fun v => W t L v * mean μ S v) volume := by
  apply ((Wint t L).mul_const R).mono'
    ((Wint t L).aestronglyMeasurable.mul (mean_meas h.mass h.measurable).aestronglyMeasurable)
  refine .of_forall fun v => ?_
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Wpos _ _ _)]
  exact mul_le_mul_of_nonneg_left (h.meanAbs _) (Wpos _ _ _).le

end AppendixE.End

namespace WitsExt.Binary
open MeasureTheory Real Set AppendixA AppendixE.End AppendixD.Bayes AppendixD.Overlap
set_option maxHeartbeats 1600000

variable {t L R ν a c : ℝ}

private theorem cap (hr : 0 < R) (hv : 0 ≤ ν) (v : ℝ) :
    W t L v * (ν*exp (ν/2)*slopeCap R v) ≤
    (W t L v*(R/2) + (W t L v * exp (R*v)+(Iio 0).indicator (W t L) v-W t L v)/R)
      * (ν*exp (ν/2)) := by
  rw [mul_left_comm, mul_comm (ν*exp (ν/2))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold slopeCap
  rw [mul_add,←mul_div_assoc _ _ R,mul_sub,mul_one]
  apply add_le_add le_rfl (div_le_div_of_nonneg_right _ hr.le)
  rcases lt_or_ge v 0 with h|h
  · rw [max_eq_right h.le, mul_zero, exp_zero, mul_one, indicator_of_mem (mem_Iio.mpr h)]
    linarith only [mul_pos (Wpos t L v) (exp_pos (R*v))]
  rw [max_eq_left h, indicator_of_notMem (show v ∉ Iio 0 from not_lt.mpr h), add_zero]

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ → ℝ}

theorem posterior_bound (h : Centered μ S R ν) (ht : 0 < t)
    (hl : R*t/2 ≤ L) (hcdf : c ≤ Φ (t/2)) :
    (∫ v, W t L v * mean μ S v) ≤ (∫ v, W t L v)*debit t L R ν c := by
  have hi := Wint t L
  have he := Wtilt t L R
  have hu := hi.indicator (measurableSet_Iio (a := 0))
  have ha : Integrable (fun v => W t L v * exp (R*v)+(Iio 0).indicator (W t L) v) volume :=
    he.add hu
  have hb : Integrable (fun v => W t L v * exp (R*v)+(Iio 0).indicator (W t L) v-W t L v)
      volume := ha.sub hi
  have hc : Integrable (fun v => W t L v*(R/2) +
      (W t L v*exp (R*v)+(Iio 0).indicator (W t L) v-W t L v)/R) volume :=
    (hi.mul_const (R/2)).add (hb.div_const _)
  refine (integral_mono (h.intMW t L) (hc.mul_const (ν*exp (ν/2))) (fun v =>
    (mul_le_mul_of_nonneg_left (h.posterior_shift v) (Wpos t L v).le).trans
      (cap h.radius h.nonneg v))).trans ?_
  rw [integral_mul_const,integral_add (hi.mul_const _) (hb.div_const _),
    integral_mul_const,integral_div,integral_sub ha hi,integral_add he hu,
    integral_indicator measurableSet_Iio]
  have hh := Wmgf ht h.radius hl
  have hv := h.nonneg
  have htail := (W_negative ht ((div_nonneg (mul_nonneg h.radius.le ht.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans hl)).trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left hcdf 1) (integral_nonneg fun v => (Wpos t L v).le))
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub (add_le_add hh htail) le_rfl) h.radius.le))
    (by positivity))
  unfold debit
  exact le_of_eq (by ring)

theorem cdf96 {x : ℝ} (hx : 1.90 ≤ x) : 0.96 ≤ Φ x := by
  have hp : 0 < x := by linarith
  have he : 5.3 ≤ exp (1/2*x^2) := by
    calc
      (5.3:ℝ) ≤ (1.15:ℝ)^12 := by norm_num
      _ ≤ exp 0.15 ^ 12 := pow_le_pow_left₀ (by norm_num)
            (by linarith [add_one_le_exp 0.15]) _
      _ = exp (↑(12:ℕ) * 0.15) := (exp_nat_mul _ _).symm
      _ ≤ exp (1/2*x^2) := exp_le_exp.mpr (by norm_num; nlinarith)
  have hf : NormalTail.φ x ≤ 0.076 := by
    rw [NormalTail.φ, neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [NormalTail.c_bounds.2]
  have hq : NormalTail.Q x ≤ 0.04 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    exact (NormalTail.mills_upper x).trans (hf.trans (by linarith))
  rw [NormalTail.Q, integral_Ici_eq_integral_Ioi,
    show NormalTail.φ = phi by
      funext y
      unfold NormalTail.φ NormalTail.c phi
      rw [show π/(1/2) = 2*π by ring,show -(1/2)*y^2 = -y^2/2 by ring]
      ring, ← survival] at hq
  linarith

end WitsExt.Binary

namespace AppendixE.End
open MeasureTheory Real AppendixA AppendixD.Bayes AppendixD.Overlap WitsExt.Binary

variable {t L R ν : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ → ℝ}

theorem Centered.estimate (h : Centered μ S R ν) (ht : 3.80 ≤ t)
    (hl : R*t/2 ≤ L) :
    (∫ v, W t L v * mean μ S v) ≤ (∫ v, W t L v)*allowance t L R ν :=
  posterior_bound h (by linarith) hl (cdf96 (by linarith))

#print axioms Centered.estimate
end AppendixE.End
