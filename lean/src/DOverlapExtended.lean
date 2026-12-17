import DOverlap
import Mathlib.MeasureTheory.Measure.Support

/-! For small d the exponential moments in the general ordered-support
bound can be infinite, even if the action laws have finite second moments.
State this version using nonnegative extended real integrals. The choice
d = 2, a = 1/2 has no tilt and always proves integrability of the charge. -/
noncomputable section
namespace AppendixD.Overlap
open MeasureTheory Set Real AppendixA Bayes
set_option maxHeartbeats 1800000

def extMoment (μ : Measure ℝ) (S : ℝ → ℝ) (k z : ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (exp (k*(S x-z))) ∂μ

section
variable {μ ν : Measure ℝ} {S T : ℝ → ℝ}

theorem extMoment_pos (hm : 0 < μ univ) (hs : Measurable S) (k z : ℝ) :
    0 < extMoment μ S k z := by
  unfold extMoment
  rw [lintegral_pos_iff_support (by fun_prop),Function.support_eq_univ
    (fun x => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')]
  exact hm

theorem extMoment_int (hs : Measurable S) {k z : ℝ} (h : extMoment μ S k z ≠ ⊤) :
    Integrable (fun x => exp (k*(S x-z))) μ :=
  ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)).mpr (lt_top_iff_ne_top.mpr h)⟩

theorem extMoment_eq {k z : ℝ} (hi : Integrable (fun x => exp (k*(S x-z))) μ) :
    extMoment μ S k z = ENNReal.ofReal (moment μ S k z) :=
  (ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)).symm

end

section
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S T : ℝ → ℝ}

theorem charge_int_means
    (hm : 0 < μ univ) (hn : 0 < ν univ) (hs : Measurable S) (ht : Measurable T)
    (ho : ∀ y, mean μ S y ≤ mean ν T y) :
    Integrable (charge μ ν S T) volume := by
  refine (ordered_means hm hn hs ht ho (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    (show (0:ℝ) < 2 by norm_num) ?_ ?_).1 <;> norm_num [kappa]

theorem ordered_means_extended
    (hm : 0 < μ univ) (hn : 0 < ν univ) (hs : Measurable S) (ht : Measurable T)
    (ho : ∀ y, mean μ S y ≤ mean ν T y)
    {a d : ℝ} (ha : 0 < a) (hu : a < 1) (hd : 0 < d) :
    Integrable (charge μ ν S T) volume ∧
    ENNReal.ofReal (penalty μ ν S T) ≤
      ENNReal.ofReal (π*d*phi 0/sin (π*a)*exp (-(a*(1-a)*d^2)/2))*
      (extMoment μ S (kappa a (1-a) d/a) 0 ^ a*
       extMoment ν T (-kappa a (1-a) d/(1-a)) d ^ (1-a)) := by
  refine ⟨charge_int_means hm hn hs ht ho,?_⟩
  have hb := sub_pos.mpr hu
  have hsin : 0 < sin (π*a) := Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by simpa using mul_lt_mul_of_pos_left hu pi_pos)
  have hC : 0 < π*d*phi 0/sin (π*a)*exp (-(a*(1-a)*d^2)/2) := by
    unfold phi
    positivity
  have hC' := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases hl : extMoment μ S (kappa a (1-a) d/a) 0 = ⊤
  · rw [hl,ENNReal.top_rpow_of_pos ha,ENNReal.top_mul
      (ENNReal.rpow_pos_of_nonneg (extMoment_pos hn ht _ _) hb.le).ne',
      ENNReal.mul_top hC']
    exact le_top
  by_cases hr : extMoment ν T (-kappa a (1-a) d/(1-a)) d = ⊤
  · rw [hr,ENNReal.top_rpow_of_pos hb,ENNReal.mul_top
      (ENNReal.rpow_pos_of_nonneg (extMoment_pos hm hs _ _) ha.le).ne',
      ENNReal.mul_top hC']
    exact le_top
  have hL := extMoment_int hs hl
  have hR := extMoment_int ht hr
  have hN (ρ : Measure ℝ) (f : ℝ → ℝ) (k z : ℝ) : 0 ≤ moment ρ f k z :=
    integral_nonneg fun _ => (exp_pos _).le
  rw [extMoment_eq hL,extMoment_eq hR,
    ENNReal.ofReal_rpow_of_nonneg (hN _ _ _ _) ha.le,
    ENNReal.ofReal_rpow_of_nonneg (hN _ _ _ _) hb.le,
    ← ENNReal.ofReal_mul (rpow_nonneg (hN _ _ _ _) _),
    ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal (ordered_means hm hn hs ht ho ha hu hd hL hR).2

end

variable {μ ν : Measure ℝ} {S T : ℝ → ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem charge_int {c : ℝ}
    (hm : 0 < μ univ) (hn : 0 < ν univ) (hs : Measurable S) (ht : Measurable T)
    (hs' : ∀ᵐ x ∂μ, S x ≤ c) (ht' : ∀ᵐ x ∂ν, c ≤ T x) :
    Integrable (charge μ ν S T) volume :=
  charge_int_means hm hn hs ht
    (fun y => (mean_le hm hs hs' y).trans (le_mean hn ht ht' y))

theorem ordered_extended {c : ℝ}
    (hm : 0 < μ univ) (hn : 0 < ν univ) (hs : Measurable S) (ht : Measurable T)
    (hs' : ∀ᵐ x ∂μ, S x ≤ c) (ht' : ∀ᵐ x ∂ν, c ≤ T x)
    {a d : ℝ} (ha : 0 < a) (hu : a < 1) (hd : 0 < d) :
    Integrable (charge μ ν S T) volume ∧
    ENNReal.ofReal (penalty μ ν S T) ≤
      ENNReal.ofReal (π*d*phi 0/sin (π*a)*exp (-(a*(1-a)*d^2)/2))*
      (extMoment μ S (kappa a (1-a) d/a) 0 ^ a*
       extMoment ν T (-kappa a (1-a) d/(1-a)) d ^ (1-a)) :=
  ordered_means_extended hm hn hs ht
    (fun y => (mean_le hm hs hs' y).trans (le_mean hn ht ht' y)) ha hu hd

#print axioms ordered_extended

/-- Lemma D.4 on action measures. Extended moments allow divergent
exponential integrals even when the two second moments are finite. -/
theorem point_addition (hm : μ ≠ 0) (hn : ν ≠ 0)
    (ho : ∀ y, mean μ id y ≤ mean ν id y)
    {a d : ℝ} (ha : 0 < a) (hu : a < 1) (hd : 0 < d) :
    Integrable (charge μ ν id id) volume ∧
    ENNReal.ofReal (penalty μ ν id id) ≤
      ENNReal.ofReal (π*d*phi 0/sin (π*a)*exp (-(a*(1-a)*d^2)/2))*
      (extMoment μ id (kappa a (1-a) d/a) 0 ^ a*
       extMoment ν id (-kappa a (1-a) d/(1-a)) d ^ (1-a)) := by
  exact ordered_means_extended (Measure.measure_univ_pos.mpr hm) (Measure.measure_univ_pos.mpr hn)
    measurable_id measurable_id ho ha hu hd

/-- Ordered action measures in the wording of the lemma. No moment
hypothesis is needed for this extended-real inequality. -/
theorem ordered_laws (hm : μ ≠ 0) (hn : ν ≠ 0)
    (h : ∀ s ∈ μ.support, ∀ t ∈ ν.support, s ≤ t)
    {a d : ℝ} (ha : 0 < a) (hu : a < 1) (hd : 0 < d) :
    Integrable (charge μ ν id id) volume ∧
    ENNReal.ofReal (penalty μ ν id id) ≤
      ENNReal.ofReal (π*d*phi 0/sin (π*a)*exp (-(a*(1-a)*d^2)/2))*
      (extMoment μ id (kappa a (1-a) d/a) 0 ^ a*
       extMoment ν id (-kappa a (1-a) d/(1-a)) d ^ (1-a)) := by
  obtain ⟨t,ht⟩ := Measure.nonempty_support hn
  have hb : BddAbove μ.support := ⟨t,fun s hs => h s hs t ht⟩
  have hs : ∀ᵐ s ∂μ, s ∈ μ.support := Measure.support_mem_ae
  have ht' : ∀ᵐ t ∂ν, t ∈ ν.support := Measure.support_mem_ae
  have h1 := Measure.measure_univ_pos.mpr hm
  have h2 := Measure.measure_univ_pos.mpr hn
  have hl : ∀ᵐ x ∂μ, id x ≤ sSup μ.support := hs.mono fun _ h' => le_csSup hb h'
  have hr : ∀ᵐ x ∂ν, sSup μ.support ≤ id x := ht'.mono fun t' h' =>
    csSup_le (Measure.nonempty_support hm) (fun s hs' => h s hs' t' h')
  exact point_addition hm hn (fun y => (mean_le h1 measurable_id hl y).trans
    (le_mean h2 measurable_id hr y)) ha hu hd

#print axioms ordered_laws
end AppendixD.Overlap
