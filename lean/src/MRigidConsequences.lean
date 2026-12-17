import MRigidPolicy
import MRigidShift
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Stationarity under Gaussian noise, immediately before Proposition 3.1. -/
noncomputable section
namespace MainPaper.Rigid
open MeasureTheory AppendixA AppendixF Set
set_option maxHeartbeats 1400000

variable {a : ℝ} {G : Measure ℝ} {S : ℝ → ℝ} {P : Measure (ℝ × ℝ)}

/-- A best response to the receiver fitted to its own law is stationary.
The best-response condition is needed only almost surely. -/
theorem sender_of_best [IsProbabilityMeasure G] (ha : 0 < a) (hs : Measurable S)
    (hm : Integrable (fun x => (S x)^2) G)
    (hb : ∀ᵐ x ∂G, ∀ v : ℝ, a*(S x - x)^2 + risk (Mix.g (G.map S)) (S x) ≤
      a*(v - x)^2 + risk (Mix.g (G.map S)) v) : Sender a G S := by
  have hn := (Measure.map_ne_zero_iff hs.aemeasurable).mpr (IsProbabilityMeasure.ne_zero G)
  refine ⟨ha,hs,hm,?_⟩
  filter_upwards [hb] with x hx
  have hmin : IsLocalMin (fun v => a*(v-x)^2 + risk (Mix.g (G.map S)) v) (S x) :=
    Filter.Eventually.of_forall hx
  have hd := (Mix.estimator hn).risk_diff (S x)
  have he := hmin.hasDerivAt_eq_zero
    (((((hasDerivAt_id' (S x)).sub_const x).pow 2).const_mul a).add hd)
  norm_num at he
  rw [inverse,hd.deriv,← sub_eq_iff_eq_add',eq_div_iff (mul_pos two_pos ha).ne']
  linarith only [he]

/-- Stationarity and translation invariance imply equality of means.
State integrability follows from the action moment and stationarity. -/
theorem Stationary.means [IsProbabilityMeasure P] (h : Stationary a P) :
    Integrable Prod.fst P ∧ Integrable Prod.snd P ∧
      (∫ p, p.2 ∂P) = ∫ p, p.1 ∂P := by
  let d := deriv (risk (Mix.g P.snd))
  obtain ⟨hd,hz⟩ := translation_zero h.moment
  have hi : Integrable (fun p : ℝ × ℝ => d p.2) P := hd.comp_measurable measurable_snd
  have h2 : Integrable (fun p : ℝ × ℝ => p.2^2) P := h.moment.comp_measurable measurable_snd
  have hv : Integrable Prod.snd P :=
    ((memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr h2).integrable
      (by norm_num)
  have he : Prod.fst =ᵐ[P] fun p => p.2 + d p.2 / (2*a) := h.relation
  refine ⟨(hv.add (hi.div_const _)).congr he.symm,hv,?_⟩
  have h0 : (∫ p, d p.2 ∂P) = 0 := by
    rw [← integral_map measurable_snd.aemeasurable (measurable_deriv _).aestronglyMeasurable]
    exact hz
  rw [integral_congr_ae he,integral_add hv (hi.div_const _),integral_div,h0,zero_div,add_zero]

/-- The threshold balance holds for any measurable set of states. -/
theorem Sender.balance [IsProbabilityMeasure G] (h : Sender a G S)
    {E : Set ℝ} (hE : MeasurableSet E) :
    2*a*(∫ x in Eᶜ, S x - x ∂G) = -(∫ x in Eᶜ, deriv (risk (Mix.g (G.map S))) (S x) ∂G) ∧
    -(∫ x in Eᶜ, deriv (risk (Mix.g (G.map S))) (S x) ∂G) =
       ∫ v, deriv (risk (Mix.g (G.map S))) v ∂(G.restrict E).map S := by
  have : IsProbabilityMeasure (G.map S) := Measure.isProbabilityMeasure_map h.meas.aemeasurable
  obtain ⟨hd,hz⟩ := translation_zero h.moment_map
  have hm := (measurable_deriv (risk (Mix.g (G.map S))))
  rw [integral_map h.meas.aemeasurable hm.aestronglyMeasurable] at hz
  constructor
  · rw [← integral_const_mul,← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h.relation] with x hx
    rw [inverse] at hx
    have he := (eq_div_iff (mul_pos two_pos h.pos).ne').mp (sub_eq_iff_eq_add'.mpr hx)
    linarith only [he]
  · rw [integral_map h.meas.aemeasurable hm.aestronglyMeasurable]
    have he := integral_add_compl hE (hd.comp_measurable h.meas)
    exact (eq_neg_of_add_eq_zero_left (he.trans hz)).symm

theorem Sender.threshold [IsProbabilityMeasure G] (h : Sender a G S) (t : ℝ) :
    2*a*(∫ x in Ioi t, S x - x ∂G) = -(∫ x in Ioi t, deriv (risk (Mix.g (G.map S))) (S x) ∂G) ∧
    -(∫ x in Ioi t, deriv (risk (Mix.g (G.map S))) (S x) ∂G) =
       ∫ v, deriv (risk (Mix.g (G.map S))) v ∂(G.restrict (Iic t)).map S := by
  simpa only [compl_Iic] using h.balance (measurableSet_Iic (a := t))
end MainPaper.Rigid
