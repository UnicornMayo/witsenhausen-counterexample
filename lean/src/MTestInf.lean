import MTestQuadratic
import MTestGain
import Mathlib.Data.EReal.Operations

/-! All signed linear combinations, including those with no finite lower
bound. The reference density is removed before forming the quotient. -/
noncomputable section
namespace MainPaper.Gaussian
open MeasureTheory AppendixA
open scoped ENNReal
set_option maxHeartbeats 1800000

def quotient (a b : ℝ) : ℝ≥0∞ := ENNReal.ofReal (b^2) / ENNReal.ofReal a

theorem quotient_zero : quotient 0 0 = 0 := by simp [quotient]
theorem quotient_singular {b : ℝ} (hb : b ≠ 0) : quotient 0 b = ∞ := by
  rw [quotient,ENNReal.ofReal_zero,ENNReal.div_zero
    (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_ne_zero hb))]

theorem quotient_positive {a : ℝ} (ha : 0 < a) (b : ℝ) :
    quotient a b = ENNReal.ofReal (b^2 / a) := by
  rw [quotient,ENNReal.ofReal_div_of_pos ha]

lemma gain_scale {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (b : ℝ) :
    gain (a*p) (b*p) = quotient a b * ENNReal.ofReal p := by
  rw [gain,ite_eq_right (mul_nonneg ha hp.le).not_gt,quotient,mul_pow,sq p,← mul_assoc,
    ENNReal.ofReal_mul (mul_nonneg (sq_nonneg b) hp.le),ENNReal.ofReal_mul ha,
    ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (sq_nonneg b),div_eq_mul_inv,div_eq_mul_inv]
  ac_rfl

lemma le_ereal_sub {r c : ℝ} {L : ℝ≥0∞} :
    (r:EReal) ≤ (c:EReal) - L ↔ 0 ≤ c-r ∧ L ≤ ENNReal.ofReal (c-r) := by
  by_cases h : L = ∞
  · rw [h,EReal.coe_ennreal_top,EReal.sub_top]
    simp [not_le.mpr (EReal.bot_lt_coe r),ENNReal.ofReal_ne_top]
  rw [← EReal.coe_ennreal_toReal h, ← EReal.coe_sub,EReal.coe_le_coe_iff]
  constructor
  · intro he
    have hh : L.toReal ≤ c-r := by linarith only [he]
    have hr := ENNReal.toReal_nonneg.trans hh
    exact ⟨hr,(ENNReal.le_ofReal_iff_toReal_le h hr).mpr hh⟩
  rintro ⟨hr,he⟩
  linarith only [(ENNReal.le_ofReal_iff_toReal_le h hr).mp he]

variable {ι : Type*} [Fintype ι] (T : ι → Test) (α : ι → ℝ)

def savings := ∫⁻ y, gain (A T α y) (B T α y)

def costIntegral :=
  ∫⁻ y, quotient (C₂ T α y) (C₁ T α y) * ENNReal.ofReal (phi y)

open scoped Classical in
def lower : EReal :=
  if ∀ᵐ y ∂volume, 0 ≤ C₂ T α y then
    (base T α : EReal) - costIntegral T α
  else ⊥

theorem savings_eq (h : ∀ᵐ y ∂volume, 0 ≤ C₂ T α y) :
    savings T α = costIntegral T α := by
  apply lintegral_congr_ae
  filter_upwards [h] with y hy
  have H := gain_scale hy (phi_pos y) (C₁ T α y)
  unfold C₁ C₂ at H
  rw [div_mul_cancel₀ _ (phi_pos y).ne',div_mul_cancel₀ _ (phi_pos y).ne'] at H
  exact H

theorem savings_top (h : ¬ ∀ᵐ y ∂volume, 0 ≤ C₂ T α y) : savings T α = ∞ := by
  apply lintegral_eq_top_of_measure_eq_top_ne_zero
    (measurable_gain (A_meas T α) (B_meas T α)).aemeasurable
  intro he
  apply h
  rw [ae_iff]
  refine measure_mono_null ?_ he
  intro y hy
  have ht : C₂ T α y < 0 := lt_of_not_ge hy
  rw [C₂,div_lt_iff₀ (phi_pos _),zero_mul] at ht
  exact ite_eq_left ht

theorem lower_eq : lower T α = (base T α : EReal) - savings T α := by
  unfold lower
  split
  next h => rw [savings_eq T α h]
  next h => rw [savings_top T α h,EReal.coe_ennreal_top,EReal.sub_top]

theorem lower_iff (r : ℝ) :
    (r : EReal) ≤ lower T α ↔ ∀ g : ℝ → ℝ, Estimator g → r ≤ objective T α g := by
  rw [lower_eq,le_ereal_sub,savings,← gain_iff (A_meas T α) (B_meas T α)
    (fun _ hg => difference_int T α hg)]
  exact forall_congr' fun _ => forall_congr' fun hg => by
    rw [difference T α hg]
    exact sub_le_sub_iff_left _

def prices : Set EReal := {p | ∃ g : ℝ → ℝ, Estimator g ∧ p = (objective T α g : EReal)}

theorem price_iff (r : ℝ) :
    (r:EReal) ≤ sInf (prices T α) ↔ ∀ g : ℝ → ℝ, Estimator g → r ≤ objective T α g := by
  constructor
  · exact fun h g hg => EReal.coe_le_coe_iff.mp
      (h.trans (sInf_le (s:=prices T α) ⟨g,hg,rfl⟩))
  intro h
  apply le_sInf
  rintro _ ⟨g,hg,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (h g hg)

/-- The infimum in Theorem 4.1 is taken in the extended reals. -/
theorem infimum : sInf (prices T α) = lower T α := by
  have hb (r : ℝ) : (r:EReal) ≤ sInf (prices T α) ↔ (r:EReal) ≤ lower T α :=
    (price_iff T α r).trans (lower_iff T α r).symm
  apply le_antisymm
  · by_contra! h
    obtain ⟨r,h1,h2⟩ := EReal.exists_between_coe_real h
    exact h1.not_ge ((hb r).mp h2.le)
  by_contra! h
  obtain ⟨r,h1,h2⟩ := EReal.exists_between_coe_real h
  exact h1.not_ge ((hb r).mpr h2.le)
end MainPaper.Gaussian
