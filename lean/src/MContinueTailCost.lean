import MContinueRisk

/-! Recover the finite control and receiver terms from the extended cost
on the continuation region. -/

noncomputable section
namespace MainPaper.Continue
open MeasureTheory AppendixA AppendixD
set_option maxHeartbeats 1000000

def tailCost (a : ℝ) (H : Measure ℝ) (S g : ℝ → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (a * (S x - x)^2) + e g (S x) ∂H

theorem joint_of_restrict {G : Measure ℝ} {S g : ℝ → ℝ} (hS : Measurable S)
    (hj : Overlap.joint (G.map S) id g) (I : Set ℝ) :
    Overlap.joint ((G.restrict I).map S) id g := by
  unfold Overlap.joint at hj ⊢
  exact hj.mono_measure (Measure.prod_mono (Measure.map_mono Measure.restrict_le_self hS) le_rfl)

theorem tailCost_eq {a : ℝ} {H : Measure ℝ} [IsFiniteMeasure H] {S g : ℝ → ℝ}
    (ha : 0 ≤ a) (hS : Measurable S) (hc : Integrable (fun x => (S x-x)^2) H)
    (hj : Overlap.joint (H.map S) id g) :
    tailCost a H S g = ENNReal.ofReal
      (a * (∫ x, (S x - x)^2 ∂H) + ∫ s, risk g s ∂H.map S) := by
  have hr : Integrable (risk g) (H.map S) := hj.risk_int
  have he : ∀ᵐ s ∂H.map S, e g s = ENNReal.ofReal (risk g s) := by
    unfold Overlap.joint at hj
    filter_upwards [hj.prod_right_ae] with s hs
    apply e_real
    rw [one_square]
    exact hs
  have hrec : (∫⁻ x, e g (S x) ∂H) = ENNReal.ofReal (∫ s, risk g s ∂H.map S) := by
    rw [lintegral_congr_ae (ae_of_ae_map hS.aemeasurable he),
      integral_map hS.aemeasurable hr.aestronglyMeasurable]
    exact (ofReal_integral_eq_lintegral_ofReal (hr.comp_measurable hS)
      (ae_of_all _ fun x ↦ risk_nonneg g (S x))).symm
  have hm : Measurable (fun x ↦ ENNReal.ofReal (a * (S x - x)^2)) :=
    (measurable_const.mul ((hS.sub measurable_id).pow_const 2)).ennreal_ofReal
  rw [tailCost, lintegral_add_left hm, hrec,
    ← ofReal_integral_eq_lintegral_ofReal (hc.const_mul a)
      (ae_of_all _ fun _ ↦ mul_nonneg ha (sq_nonneg _)), integral_const_mul,
    ENNReal.ofReal_add (mul_nonneg ha (integral_nonneg fun _ ↦ sq_nonneg _))
      (integral_nonneg (risk_nonneg g))]

#print axioms MainPaper.Continue.joint_of_restrict
#print axioms MainPaper.Continue.tailCost_eq

end MainPaper.Continue
