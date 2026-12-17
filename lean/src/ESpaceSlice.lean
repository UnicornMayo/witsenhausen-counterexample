import ESpaceMoment
import ESpaceOdds

/-! Each outward-oriented half-law consists of one centred adjacent
group and the part of the law farther from the shared switch. -/
noncomputable section
namespace AppendixE.Space
open Real Set MeasureTheory AppendixA AppendixD Bayes Overlap AppendixE.End
set_option maxHeartbeats 2100000

structure Slice (μ ν : Measure ℝ) (T : ℝ → ℝ) (s N : ℝ) : Prop where
  central : Centered μ T 0.375 0.011
  positive : 0 < s
  far : ∀ᵐ x ∂ν, T x ≤ -s
  size : ν.real univ ≤ N * μ.real univ

namespace Slice
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : ℝ → ℝ} {s N : ℝ} (h : Slice μ ν T s N)
include h

theorem mean_bound (v : ℝ) :
    mean (ν+μ) T v ≤ 0.375 ∧ mean (ν+μ) T v ≤ shiftBound v := by
  have hm := h.central.measurable
  have hp : 0 < (ν+μ) univ := by
    rw [Measure.add_apply]
    exact h.central.mass.trans_le (le_add_of_nonneg_left bot_le)
  have hfar : ∀ᵐ x ∂ν, T x ≤ 0 := h.far.mono fun x hx => hx.trans (neg_nonpos.mpr h.positive.le)
  constructor
  · refine mean_le hp hm ?_ _
    rw [ae_add_measure_iff]
    exact ⟨hfar.mono fun _ hx => hx.trans (by norm_num),
      h.central.bound.mono fun _ hx => (abs_le.mp hx).2⟩
  have hi : (∫ x, T x * lk T v x ∂ν) ≤ 0 :=
    integral_nonpos_of_ae (hfar.mono fun _ hx =>
      mul_nonpos_of_nonpos_of_nonneg hx (lk_pos _ _ _).le)
  have hj := mul_le_mul_of_nonneg_right (h.central.posterior_shift v)
    (pos h.central.mass hm v).le
  rw [mean_mul h.central.mass hm] at hj
  have hn : 0 ≤ den ν T v := integral_nonneg fun _ => (lk_pos _ _ _).le
  rw [←mul_le_mul_iff_left₀ (pos hp hm v),mean_mul hp hm,
    integral_add_measure (first_int hm v) (first_int hm v),
    show den (ν+μ) T v=den ν T v+den μ T v from integral_add_measure (lk_int hm v) (lk_int hm v)]
  change _ ≤ shiftBound v * _ at hj
  linarith only [hj,hi,mul_nonneg (J_nonneg v) hn]

theorem lower (v : ℝ) :
    μ.real univ * exp (-0.011/2) * phi v ≤ den (ν+μ) T v := by
  have hm := h.central.measurable
  have hn : 0 ≤ den ν T v := integral_nonneg fun _ => (lk_pos _ _ _).le
  rw [show den (ν+μ) T v=den ν T v+den μ T v from integral_add_measure (lk_int hm v) (lk_int hm v)]
  exact (h.central.lower v).trans (le_add_of_nonneg_left hn)

omit h in
private theorem tangent (a v u : ℝ) :
    phi (v-u) ≤ exp (a*u) * (phi a * exp (a*(a-v))) := by
  unfold phi
  rw [div_mul_eq_mul_div,←mul_div_assoc,←exp_add,←exp_add]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [sq_nonneg (v-u-a)]))
    (sqrt_nonneg _)

theorem upper {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3.20)
    (hs : 0.78*a^2*0.011+N*exp (-s*a) ≤ 0.09) (v : ℝ) :
    den (ν+μ) T v ≤ 1.09 * (μ.real univ * (phi a*exp (a*(a-v)))) := by
  let C := phi a * exp (a*(a-v))
  have hc : 0 < C := mul_pos (phi_pos _) (exp_pos _)
  have hm := h.central.measurable
  have hi : den ν T v ≤ ν.real univ*(exp (-s*a)*C) := by
    rw [←smul_eq_mul,←integral_const]
    refine integral_mono_ae (lk_int hm v) (integrable_const _) ?_
    filter_upwards [h.far] with x hx
    exact (tangent a v (T x)).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hx ha])) hc.le)
  have hg := h.central.int
  have hj := h.central.int2
  have hh : den μ T v ≤ (μ.real univ+0.78*a^2*(μ.real univ*0.011))*C := by
    have hf : Integrable (fun x => 1+a*T x+0.78*a^2*T x^2) μ :=
      ((integrable_const _).add (hg.const_mul _)).add (hj.const_mul _)
    have he : den μ T v ≤ ∫ x, (1+a*T x+0.78*a^2*T x^2)*C ∂μ := by
      refine integral_mono_ae (lk_int hm v) (hf.mul_const _) ?_
      filter_upwards [h.central.bound] with x hx
      apply (tangent a v (T x)).trans (mul_le_mul_of_nonneg_right _ hc.le)
      have hu : a*T x ≤ 1.20 :=
        (mul_le_mul_of_nonneg_left (abs_le.mp hx).2 ha).trans (by linarith)
      exact (exp_quad hu).trans_eq (by ring)
    have hfirst : Integrable (fun x => 1+a*T x) μ := (integrable_const _).add (hg.const_mul _)
    rw [integral_mul_const,integral_add hfirst (hj.const_mul (0.78*a^2)),
      integral_add (integrable_const 1) (hg.const_mul a),integral_const,
      integral_const_mul,integral_const_mul,h.central.zero,smul_eq_mul,mul_zero,add_zero,mul_one] at he
    exact he.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left h.central.var (by positivity))) hc.le)
  rw [show den (ν+μ) T v=den ν T v+den μ T v from integral_add_measure (lk_int hm v) (lk_int hm v)]
  have hz : 0 ≤ μ.real univ := measureReal_nonneg
  change _ ≤ 1.09 * (μ.real univ * C)
  linarith only [hh,hi,mul_le_mul_of_nonneg_right h.size
    (mul_nonneg (exp_pos (-s*a)).le hc.le),mul_le_mul_of_nonneg_right hs (mul_nonneg hz hc.le)]

theorem band {a A v β u : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3.20)
    (hs : 0.78*a^2*0.011+N*exp (-s*a) ≤ 0.09)
    (hp : 0 < A) (hv : (v-a)^2=u^2)
    (he : μ.real univ * (phi a*exp (a*(a-v)))=A*exp β) :
    Band (den (ν+μ) T v) A β u := by
  have hl := h.lower v
  have he' : μ.real univ * exp (-0.011/2)*phi v =
      A*exp β*exp (-((u^2+0.011)/2)) := by
    rw [←he]
    have hf : phi v=phi a*exp (a*(a-v))*exp (-(u^2/2)) := by
      unfold phi
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←exp_add,←exp_add,
        show -a^2/2+a*(a-v)+-(u^2/2) = -(v^2)/2 by linarith only [hv]]
    rw [hf,show -((u^2+0.011)/2) = -0.011/2+-(u^2/2) by ring,exp_add (-0.011/2)]
    ring
  rw [he'] at hl
  have hpos : 0 < den (ν+μ) T v := lt_of_lt_of_le (by positivity) hl
  constructor
  · rw [le_log_iff_exp_le hpos,exp_sub,exp_add,exp_log hp,div_eq_mul_inv (A*exp β),←exp_neg]
    exact hl
  rw [log_le_iff_le_exp hpos,exp_add (log A+β),exp_log (by norm_num : (0:ℝ)<1.09),exp_add,exp_log hp,←he]
  exact (h.upper ha ha' hs v).trans_eq (mul_comm _ _)

end Slice
#print axioms Slice.mean_bound
#print axioms Slice.band
end AppendixE.Space
