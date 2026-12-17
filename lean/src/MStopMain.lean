import MStopBase
import MStopPoint
import MStopCharge
import MStopSigned
noncomputable section
namespace MainPaper.Stop
open MeasureTheory MainPaper.Continue
set_option maxHeartbeats 1500000

variable {μ ν H : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure H]
    {a p α k h : ℝ} {S g w : ℝ → ℝ}
    (d : Setup μ ν H a p α k S g w)
include d

theorem with_charge {u : ℝ → ℝ} (hu : Measurable u)
    (hu' : ∀ᵐ x ∂H, u x ≤ stage a S g x ∨
      u x ≤ affine a p h w x ∧ second ν p α k h S g x) :
    signed H u ≤ (↑(common a H S g + Rplus μ g) : EReal) := by
  have hr : 0 ≤ Rplus μ g := integral_nonneg (plus_pos _ _)
  obtain ⟨hi,hc⟩ := charge d.slope d.mass hr d.weight d.cap d.integral
  have hupp : u ≤ᵐ[H] stage a S g + (fun x => w x * Rplus μ g / (α*k)) := by
    filter_upwards [hu', d.tail_price, d.cap] with x hx hB hw
    rw [Pi.add_apply]
    rcases hx with h₁|⟨h₁,h₂,h₃⟩
    · exact h₁.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg hw.1 hr)
        (mul_pos d.slope d.mass).le))
    · exact h₁.trans (affine_point d.control d.slope d.mass hw.1 hw.2 h₂ h₃ hB)
  apply (signed_le hu (d.stage_int.add hi) hupp).trans
  apply EReal.coe_le_coe_iff.mpr
  rw [integral_add' d.stage_int hi, d.stage_eq]
  exact add_le_add le_rfl hc

omit [IsFiniteMeasure μ] [IsFiniteMeasure H] in
theorem Setup.affine_meas (h : ℝ) : Measurable (affine a p h w) := by
  have := d.weight
  unfold affine
  fun_prop

/-- Corollary 5.4, allowing an unbounded negative part of the local lower bound. -/
theorem stop {L : ℝ → ℝ} (hL : Measurable L)
    (hy : ∀ᵐ x ∂H, L x ≤ stage a S g x ∨ second ν p α k h S g x) :
    signed H (fun x => min (L x) (affine a p h w x)) ≤
      (↑(common a H S g + Rplus μ g) : EReal) := by
  apply with_charge (h:=h) d (hL.min (d.affine_meas h))
  filter_upwards [hy] with x hx
  exact hx.imp (fun h₁ => (min_le_left _ _).trans h₁) (fun h₂ => ⟨min_le_right _ _,h₂⟩)

theorem stop_only (hy : ∀ᵐ x ∂H, second ν p α k h S g x) :
    signed H (affine a p h w) ≤ (↑(common a H S g + Rplus μ g) : EReal) :=
  with_charge (h:=h) d (d.affine_meas h) (hy.mono fun _ hx => Or.inr ⟨le_rfl,hx⟩)

theorem stop_real {L : ℝ → ℝ} (hL : Measurable L)
    (hy : ∀ᵐ x ∂H, L x ≤ stage a S g x ∨ second ν p α k h S g x)
    (hi : Integrable (fun x => min (L x) (affine a p h w x)) H) :
    (∫ x, min (L x) (affine a p h w x) ∂H) ≤ common a H S g + Rplus μ g := by
  have hu := stop d hL hy
  rw [signed_eq hi] at hu
  exact EReal.coe_le_coe_iff.mp hu

theorem stop_only_real (hx : Integrable id H) (hy : ∀ᵐ x ∂H, second ν p α k h S g x) :
    (∫ x, affine a p h w x ∂H) ≤ common a H S g + Rplus μ g := by
  have hu := stop_only d hy
  have hi : Integrable (affine a p h w) H := affine_int d.weight d.cap hx a p h
  rw [signed_eq hi] at hu
  exact EReal.coe_le_coe_iff.mp hu

omit [IsFiniteMeasure μ] [IsFiniteMeasure H] in
theorem quadratic_case (hw : ∀ x, w x = 2*a*max (h-x) 0) (x : ℝ) :
    affine a p h w x = p + a*max (h-x) 0^2 := by
  rw [affine,hw,quadratic_weight d.control]

#print axioms stop
#print axioms stop_only
#print axioms quadratic_case
end MainPaper.Stop
