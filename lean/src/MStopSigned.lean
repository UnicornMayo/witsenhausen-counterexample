import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.EReal.Operations

/-! The lower function in Corollary 5.4 can have an infinite negative
part. Domination by an integrable function ensures a finite positive part. -/
noncomputable section
namespace MainPaper.Stop
open MeasureTheory

def signed (H : Measure ℝ) (u : ℝ → ℝ) : EReal :=
  ((∫⁻ x, ENNReal.ofReal (u x) ∂H) : EReal) -
    ((∫⁻ x, ENNReal.ofReal (-u x) ∂H) : EReal)

variable {H : Measure ℝ} {u v : ℝ → ℝ}

theorem positive_finite (hv : Integrable v H) (hle : u ≤ᵐ[H] v) :
    (∫⁻ x, ENNReal.ofReal (u x) ∂H) ≠ ⊤ := by
  have h := (hasFiniteIntegral_iff_norm v).mp hv.hasFiniteIntegral
  refine (lt_of_le_of_lt (lintegral_mono_ae ?_) h).ne
  filter_upwards [hle] with x hx
  exact ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self _))

theorem signed_eq (hi : Integrable u H) :
    signed H u = (↑(∫ x, u x ∂H) : EReal) := by
  have hp := positive_finite hi (Filter.EventuallyLE.refl _ _)
  have hn := positive_finite hi.neg (Filter.EventuallyLE.refl _ _)
  simp only [Pi.neg_apply] at hn
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, EReal.coe_sub,
    EReal.coe_ennreal_toReal hp, EReal.coe_ennreal_toReal hn]
  rfl

theorem signed_le (_hu : Measurable u) (hv : Integrable v H) (hle : u ≤ᵐ[H] v) :
    signed H u ≤ (↑(∫ x, v x ∂H) : EReal) := by
  rw [← signed_eq hv]
  apply EReal.sub_le_sub
  · apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    exact lintegral_mono_ae (hle.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
  · apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    exact lintegral_mono_ae (hle.mono fun _ hx => ENNReal.ofReal_le_ofReal (neg_le_neg hx))

#print axioms signed_eq
#print axioms signed_le
end MainPaper.Stop
