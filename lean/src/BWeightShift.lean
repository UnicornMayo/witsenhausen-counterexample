import BPrices

noncomputable section
namespace WitsExt.Gap
open Real MeasureTheory
open AppendixA (phi phi_pos)
set_option maxHeartbeats 1500000
variable {ρ : Weight} {w d r : ℝ}

def correction (ρ : Weight) (w d y : ℝ) :=
  1 + ((ρ.f y)⁻¹ - 1) * exp (d*y-d^2/2) / w

lemma shift_phi (y d : ℝ) : phi (y-d) = phi y * exp (d*y-d^2/2) := by
  unfold phi
  rw [div_mul_eq_mul_div,← exp_add]
  congr 2
  ring

/-- Equation weight-transfer, with every denominator positive. -/
theorem weight_transfer (hw : 0 < w) (hρ : ∀ x, 0 < ρ.f x) (d y : ℝ) :
    1 / (w * (ρ.f y * phi y)) + 1 / phi (y-d) =
      1 / (w * phi y) + correction ρ w d y / phi (y-d) := by
  have hp := phi_pos y
  have hm := hρ y
  rw [shift_phi,correction]
  field_simp
  ring

lemma term_inv (hw : 0 < w) (hρ : ∀ x, 0 < ρ.f x) (d y : ℝ) :
    term ρ w d y = d^2 / (1 / (w * (ρ.f y * phi y)) + 1 / phi (y-d)) := by
  have hp := phi_pos y
  have hq := phi_pos (y-d)
  have hm := hρ y
  unfold term
  field_simp
  ring

lemma correction_one (hw : 0 < w) (hρ : ∀ x, 0 < ρ.f x) (d y : ℝ) :
    1 ≤ correction ρ w d y := by
  have hh : 1 ≤ (ρ.f y)⁻¹ := (one_le_inv₀ (hρ y)).mpr (ρ.hi y)
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (sub_nonneg.mpr hh) (exp_pos _).le) hw.le)

theorem weight_term (hw : 0 < w) (hρ : ∀ x, 0 < ρ.f x)
    (y : ℝ) (hb : correction ρ w d y ≤ 1+r) :
    term one (w*(1+r)) d y / (1+r) ≤ term ρ w d y := by
  have hc := correction_one hw hρ d y
  have hr : 0 < 1+r := by linarith
  have hp := phi_pos y
  have hq := phi_pos (y-d)
  have hm := hρ y
  rw [term_inv (mul_pos hw hr) (ρ:=one) (fun _ => zero_lt_one),term_inv hw hρ,
    div_div,weight_transfer hw hρ]
  change d^2 / ((1 / (w * (1+r) * (1 * phi y)) + 1 / phi (y-d)) * (1+r)) ≤ _
  apply div_le_div_of_nonneg_left (sq_nonneg _)
  · have hpos : 0 < correction ρ w d y := by linarith
    positivity
  rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,one_mul]
  rw [show (1+r) / (w*(1+r)*phi y) = 1/(w*phi y) by field_simp]
  exact add_le_add_right (div_le_div_of_nonneg_right hb hq.le) _

theorem weight_lower (hw : 0 < w) (hρ : ∀ x, 0 < ρ.f x)
    (hb : ∀ y, correction ρ w d y ≤ 1+r) :
    B one (w*(1+r)) d / (1+r) ≤ B ρ w d := by
  have hr : 0 < 1+r := by linarith [correction_one hw hρ d 0,hb 0]
  rw [formula,formula,← integral_div]
  exact integral_mono ((term_int one (mul_pos hw hr).le d).div_const _) (term_int ρ hw.le d)
    (fun y => weight_term hw hρ y (hb y))

/-- The old positive-weight integral is a specialization. -/
theorem old_pair (hw : 0 < w) (hρ : ∀ x, 0 < ρ.f x) (d : ℝ) :
    B ρ w d = AppendixB.pair (fun y => w * ρ.f y) d := by
  rw [formula,AppendixB.pair]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  rw [term_inv hw hρ]
  simp only [one_div,mul_assoc]
end WitsExt.Gap
