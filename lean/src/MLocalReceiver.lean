import MScalarRestrict

/-! Cost comparison for Proposition 5.2. Fitting the receiver on the
retained interval cannot increase the cost of a policy. The finite-error
hypothesis is joint integrability in the action and observation variables. -/
noncomputable section
namespace MainPaper.Local
open MeasureTheory AppendixA AppendixD AppendixF MainPaper.Ordered MainPaper.Scalar

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}

omit [IsFiniteMeasure μ] in
/-- Express finite error directly in action and observation coordinates. -/
theorem joint_iff_finite_error : Overlap.joint μ id g ↔
    Integrable (fun z : ℝ × ℝ => (z.1 - g z.2)^2 * phi (z.2 - z.1)) (μ.prod volume) := by
  have he : Overlap.square id g = fun z : ℝ × ℝ => (z.1 - g z.2)^2 * phi (z.2 - z.1) := by
    funext z
    rw [Overlap.square, Bayes.lk, id_eq, sub_sq_comm]
  rw [Overlap.joint, he]

/-- The loss difference at almost every observation is a weighted square. -/
theorem receiver_excess (hμ : μ ≠ 0) (h2 : Integrable (fun s => s^2) μ) (g : ℝ → ℝ) :
    (Overlap.loss μ id g - Overlap.loss μ id (Mix.g μ)) =ᵐ[volume]
      (fun y => Mix.p μ y * (g y - Mix.g μ y)^2) := by
  have hj := Mix.joint_risk (Mix.estimator hμ) h2
  unfold Overlap.joint at hj
  filter_upwards [hj.prod_left_ae] with y hy
  rw [Pi.sub_apply, (Overlap.change_estimator (Mix.mass hμ) measurable_id hy g).2,
    ← Mix.g_eq, Mix.p]
  ring

/-- The exact decomposition for a nonzero finite action measure. Joint
integrability already supplies the hypotheses to interchange the integrals. -/
theorem receiver_split (hμ : μ ≠ 0) (h2 : Integrable (fun s => s^2) μ)
    (hj : Overlap.joint μ id g) :
    Integrable (risk g) μ ∧ Integrable (risk (Mix.g μ)) μ ∧
    Integrable (fun y => Mix.p μ y * (g y - Mix.g μ y)^2) volume ∧
    (∫ s, risk g s ∂μ) = GaRisk μ + ∫ y, Mix.p μ y * (g y - Mix.g μ y)^2 := by
  have hk := Mix.joint_risk (Mix.estimator hμ) h2
  have hi : Integrable (Overlap.loss μ id g) volume := Integrable.integral_prod_right hj
  have hi' : Integrable (Overlap.loss μ id (Mix.g μ)) volume := Integrable.integral_prod_right hk
  have he := receiver_excess hμ h2 g
  refine ⟨hj.risk_int, hk.risk_int, (hi.sub hi').congr he, ?_⟩
  rw [← integral_congr_ae he, integral_sub' hi hi', ← hj.fubini, ← hk.fubini]
  simp only [GaRisk, id_eq, add_sub_cancel]

theorem gaRisk_le_receiver (h2 : Integrable (fun s => s^2) μ)
    (hj : Overlap.joint μ id g) : GaRisk μ ≤ ∫ s, risk g s ∂μ := by
  by_cases hμ : μ = 0
  · simp [hμ, GaRisk]
  rw [(receiver_split hμ h2 hj).2.2.2]
  exact le_add_of_nonneg_right (integral_nonneg fun y =>
    mul_nonneg (Mix.p_pos hμ y).le (sq_nonneg _))

/-- Use the given receiver on the full action law, with no growth bound
on the receiver. This includes intervals of zero mass. -/
theorem fittedCost_restrict_receiver {a : ℝ} {G : Measure ℝ} [IsFiniteMeasure G]
    {S : ℝ → ℝ} (ha : 0 ≤ a) (hS : Measurable S)
    (hctrl : Integrable (fun x => (S x - x)^2) G)
    (h2 : Integrable (fun x => (S x)^2) G)
    (hj : Overlap.joint (G.map S) id g) (I : Set ℝ) :
    fittedCost a (G.restrict I) S ≤
      a * (∫ x, (S x - x)^2 ∂G) + ∫ s, risk g s ∂G.map S := by
  apply (fittedCost_restrict ha hS hctrl h2 I).trans
  apply add_le_add le_rfl
  apply gaRisk_le_receiver _ hj
  exact (integrable_map_measure (by fun_prop) hS.aemeasurable).mpr h2

#print axioms joint_iff_finite_error
#print axioms receiver_excess
#print axioms receiver_split
#print axioms gaRisk_le_receiver
#print axioms fittedCost_restrict_receiver
end MainPaper.Local
