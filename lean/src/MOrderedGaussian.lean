import MOrderedGaussianOrder
import FBridge
import MOrderedBase

/-! Decomposing the receiver loss against the zero estimator identifies
the fitted risk with a difference of two finite second moments. -/
noncomputable section
namespace MainPaper.Ordered
open MeasureTheory Set AppendixA AppendixD AppendixD.Bayes AppendixF
set_option maxHeartbeats 1800000

/-- Reading the consecutive support condition with extrema in the
extended real line gives exactly the pointwise order. -/
theorem ordered_supports_iff (μ : ℕ → Measure ℝ) (n : ℕ) :
    OrderedSupports μ n ↔ ∀ i, i+1 < n →
      (⨆ x ∈ (μ i).support, (x : EReal)) ≤ ⨅ y ∈ (μ (i+1)).support, (y : EReal) := by
  simp only [OrderedSupports,iSup_le_iff]
  simp only [le_iInf_iff,EReal.coe_le_coe_iff]

private theorem zero_regular : Estimator (fun _ => 0) :=
  ⟨measurable_const,0,le_rfl,by simp⟩

private theorem zero_risk (s : ℝ) : risk (fun _ => 0) s = s^2 := by
  simp only [risk,riskAt,err,zero_sub,neg_sq,integral_const_mul,phi_integral,mul_one]

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem zero_change (hμ : μ ≠ 0) (h2 : Integrable (fun s => s^2) μ) :
    (Overlap.loss μ id (fun _ => 0) - Overlap.loss μ id (Mix.g μ)) =ᵐ[volume]
      (fun y => Mix.p μ y * (Mix.g μ y)^2) := by
  have hj := Mix.joint_risk (Mix.estimator hμ) h2
  unfold Overlap.joint at hj
  filter_upwards [hj.prod_left_ae] with y hy
  rw [Pi.sub_apply,(Overlap.change_estimator (Mix.mass hμ) measurable_id hy (fun _ => 0)).2,
    ← Mix.g_eq,Mix.p]
  ring

theorem int_p_g_sq (hμ : μ ≠ 0) (h2 : Integrable (fun s => s^2) μ) :
    Integrable (fun y => Mix.p μ y * (Mix.g μ y)^2) volume := by
  have hi : Integrable (Overlap.loss μ id (fun _ => 0)) volume :=
    Integrable.integral_prod_right (Mix.joint_risk zero_regular h2)
  have hj : Integrable (Overlap.loss μ id (Mix.g μ)) volume :=
    Integrable.integral_prod_right (Mix.joint_risk (Mix.estimator hμ) h2)
  exact (hi.sub hj).congr (zero_change hμ h2)

theorem risk_eq (hμ : μ ≠ 0) (h2 : Integrable (fun s => s^2) μ) :
    (∫ s, risk (Mix.g μ) s ∂μ) = (∫ s, s^2 ∂μ) - ∫ y, Mix.p μ y * (Mix.g μ y)^2 := by
  have hi := Mix.joint_risk zero_regular h2
  have hj := Mix.joint_risk (Mix.estimator hμ) h2
  have hi' : Integrable (Overlap.loss μ id (fun _ => 0)) volume := Integrable.integral_prod_right hi
  have hj' : Integrable (Overlap.loss μ id (Mix.g μ)) volume := Integrable.integral_prod_right hj
  rw [← integral_congr_ae (zero_change hμ h2),integral_sub' hi' hj',← hi.fubini,← hj.fubini]
  simp only [id_eq,zero_risk,sub_sub_cancel]

#print axioms ordered_supports_iff
#print axioms int_p_g_sq
#print axioms risk_eq
end MainPaper.Ordered
