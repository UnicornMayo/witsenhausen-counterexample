import EEndEstimate
import Mathlib.MeasureTheory.Measure.Support

/-! Lemma E.4 on finite action laws, via a common affine minorant of the
refitting square and the mean of the two-point weight. -/
noncomputable section
namespace AppendixE.End
open MeasureTheory Real Set AppendixA AppendixD.Bayes AppendixD.Overlap
set_option maxHeartbeats 1700000

def atom (a t : ℝ) := ENNReal.ofReal a • Measure.dirac t

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ → ℝ} {R ν t L a : ℝ}

def interaction (μ : Measure ℝ) (S : ℝ → ℝ) (a t v : ℝ) :=
  den μ S v * phi (v-t) / (den μ S v + a * phi (v-t))

omit [IsFiniteMeasure μ] in
theorem charge_atom (ha : 0 < a) (v t : ℝ) :
    AppendixD.Overlap.charge μ (atom a t) S id v / a =
    (t - mean μ S v)^2 * interaction μ S a t v := by
  have hp := phi_pos (v-t)
  have hd : den (atom a t) id v = a * phi (v-t) := by
    rw [atom,den,integral_smul_measure,integral_dirac]
    simp [lk, ENNReal.toReal_ofReal ha.le]
  have hm : mean (atom a t) id v = t := by
    rw [mean,hd,atom,integral_smul_measure,integral_dirac]
    simp only [lk,id_eq,smul_eq_mul, ENNReal.toReal_ofReal ha.le]
    field_simp
  rw [AppendixD.Overlap.charge,hm,hd,interaction]
  ring_nf
  field_simp

theorem Centered.atomBounds (h : Centered μ S R ν) (ha : 0 < a) (t v : ℝ) :
    0 ≤ interaction μ S a t v ∧ interaction μ S a t v ≤ phi (v-t) := by
  have hp := phi_pos (v-t)
  have hd := pos h.mass h.measurable v
  unfold interaction
  constructor
  · positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [mul_pos ha (sq_pos_of_pos hp)]

theorem Centered.atomInt (h : Centered μ S R ν) (ha : 0 < a) (t : ℝ) :
    Integrable (fun v => AppendixD.Overlap.charge μ (atom a t) S id v / a) volume := by
  simp_rw [charge_atom ha]
  have hm : Measurable (fun v => (t-mean μ S v)^2*interaction μ S a t v) := by
    have hd := den_meas h.mass h.measurable
    have hg := mean_meas h.mass h.measurable
    unfold interaction phi
    fun_prop
  apply ((Tail.int_phi.comp_sub_right t).const_mul ((|t|+R)^2)).mono_nonneg hm.aestronglyMeasurable
  · exact .of_forall fun v => mul_nonneg (sq_nonneg _) (h.atomBounds ha t v).1
  refine .of_forall fun v => mul_le_mul ?_ (h.atomBounds ha t v).2 (h.atomBounds ha t v).1 (sq_nonneg _)
  rw [sq_le_sq]
  exact (abs_sub _ _).trans ((add_le_add le_rfl (h.meanAbs _)).trans (le_abs_self _))

theorem Centered.weight (h : Centered μ S R ν) (ha : 0 < a)
    (hL : L ≤ log (μ.real univ / a) - ν/2) (t v : ℝ) :
    W t L v ≤ interaction μ S a t v := by
  have hm : 0 < μ.real univ := ENNReal.toReal_pos h.mass.ne' (measure_ne_top _ _)
  have hc := exp_le_exp.mpr hL
  rw [exp_sub,exp_log (div_pos hm ha)] at hc
  have he : a * exp L * phi v ≤ den μ S v := by
    apply le_trans _ (h.lower v)
    apply mul_le_mul_of_nonneg_right _ (phi_pos v).le
    rw [neg_div,exp_neg,←div_eq_mul_inv]
    calc
      _ ≤ a * (μ.real univ / a / exp (ν/2)) := mul_le_mul_of_nonneg_left hc ha.le
      _ = _ := by field_simp
  have hp := phi_pos v
  have hq := phi_pos (v-t)
  have hd := pos h.mass h.measurable v
  unfold W interaction
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (phi (v-t)))]

theorem Centered.tangent (h : Centered μ S R ν) (ha : 0 < a)
    (hL : L ≤ log (μ.real univ / a) - ν/2) (t q : ℝ) :
    (∫ v, W t L v)*(2*q*t-q^2) - (∫ v, W t L v * mean μ S v)*(2*q) ≤
    penalty μ (atom a t) S id / a := by
  have hi := (Wint t L).mul_const (2*q*t-q^2)
  have hj := (h.intMW t L).mul_const (2*q)
  rw [penalty,←integral_div,←integral_mul_const,←integral_mul_const,←integral_sub hi hj]
  apply integral_mono (hi.sub hj) (h.atomInt ha t)
  intro v
  dsimp only [Pi.sub_apply]
  rw [charge_atom ha]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.weight ha hL t v) (sq_nonneg _))
  linarith only [mul_nonneg (sq_nonneg (t-mean μ S v-q)) (Wpos t L v).le]

end AppendixE.End

namespace WitsExt.Binary
open MeasureTheory Real Set AppendixA AppendixE.End AppendixD.Bayes AppendixD.Overlap
variable {t L R ν a c : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ → ℝ}

/-- The law can be presented as the image of an initial finite measure, with a
second-moment upper bound and any certified CDF lower bound. -/
theorem centered_binary (h : Centered μ S R ν) (ha : 0 < a)
    (ht : 0 < t) (hl : R*t/2 ≤ L) (hL : L ≤ log (μ.real univ / a) - ν/2)
    (hcdf : c ≤ Φ (t/2)) :
    binary t L * (max (1-ν*exp (ν/2)/t*(R/2+(exp (R*(t/2+L/t))-c)/R)) 0)^2 ≤
      penalty μ (atom a t) S id / a := by
  rw [show 1-ν*exp (ν/2)/t*(R/2+(exp (R*(t/2+L/t))-c)/R) =
    (t-debit t L R ν c)/t by unfold debit; field_simp]
  rcases le_total 0 (t-debit t L R ν c) with hh|hh
  · rw [max_eq_left (div_nonneg hh ht.le),div_pow,binary]
    rw [show t^2 * (∫ v, W t L v) * ((t-debit t L R ν c)^2/t^2) =
      (∫ v, W t L v)*(t-debit t L R ν c)^2 by field_simp]
    apply le_trans _ (h.tangent ha hL t (t-debit t L R ν c))
    linarith only [mul_le_mul_of_nonneg_right (posterior_bound h ht hl hcdf) hh]
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hh ht.le)]
  apply le_trans _ (h.tangent ha hL t 0)
  simp

/-- The terminal measure itself as the action law. -/
theorem binary_end_of_cdf (hμ : μ ≠ 0) (hr : 0 < R) (hs : μ.support ⊆ Icc (-R) R)
    (hm : ∫ x, x ∂μ = 0) (hv : ∫ x, x^2 ∂μ = μ.real univ * ν)
    (ha : 0 < a) (ht : 0 < t) (hl : R*t/2 ≤ L) (hL : L ≤ log (μ.real univ / a) - ν/2)
    (hcdf : c ≤ Φ (t/2)) :
    binary t L * (max (1-ν*exp (ν/2)/t*(R/2+(exp (R*(t/2+L/t))-c)/R)) 0)^2 ≤
      penalty μ (atom a t) id id / a := by
  have hp := Measure.measure_univ_pos.mpr hμ
  have hb : 0 < μ.real univ := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hn : 0 ≤ ν := by
    apply nonneg_of_mul_nonneg_right _ hb
    rw [←hv]
    exact integral_nonneg fun _ => sq_nonneg _
  have hs' : ∀ᵐ x ∂μ, |x| ≤ R :=
    (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).mono fun _ hx => abs_le.mpr (hs hx)
  exact centered_binary (S:=id) ⟨hp,measurable_id,hr,hn,hs',hm,hv.le⟩ ha ht hl hL hcdf

end WitsExt.Binary

namespace AppendixE.End
open MeasureTheory Real Set AppendixA AppendixD.Overlap
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ → ℝ} {R ν t L a : ℝ}

/-- The original numerical estimate from the general spacing theorem. -/
theorem Centered.binary_end (h : Centered μ S R ν) (ha : 0 < a)
    (ht : 3.80 ≤ t) (hl : R*t/2 ≤ L) (hL : L ≤ log (μ.real univ / a) - ν/2) :
    binary t L * (max (1-ν*exp (ν/2)/t*(R/2+(exp (R*(t/2+L/t))-0.96)/R)) 0)^2 ≤
      penalty μ (atom a t) S id / a :=
  WitsExt.Binary.centered_binary h ha (by linarith) hl hL (WitsExt.Binary.cdf96 (by linarith))

theorem binary_end (hμ : μ ≠ 0) (hr : 0 < R) (hs : μ.support ⊆ Icc (-R) R)
    (hm : ∫ x, x ∂μ = 0) (hv : ∫ x, x^2 ∂μ = μ.real univ * ν)
    (ha : 0 < a) (ht : 3.80 ≤ t) (hl : R*t/2 ≤ L) (hL : L ≤ log (μ.real univ / a) - ν/2) :
    binary t L * (max (1-ν*exp (ν/2)/t*(R/2+(exp (R*(t/2+L/t))-0.96)/R)) 0)^2 ≤
      penalty μ (atom a t) id id / a :=
  WitsExt.Binary.binary_end_of_cdf hμ hr hs hm hv ha (by linarith) hl hL
    (WitsExt.Binary.cdf96 (by linarith))

#print axioms Centered.binary_end
#print axioms binary_end
end AppendixE.End
