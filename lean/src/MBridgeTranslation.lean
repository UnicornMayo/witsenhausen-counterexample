import MTestData
import DFree
import ABand
import ADeriv

/-! The weighted square identity immediately preceding Proposition 4.7
and the risk bound for an arbitrary signed displacement. -/
noncomputable section
namespace MainPaper.Translation
open MeasureTheory AppendixA
set_option maxHeartbeats 1700000

def E (g : ℝ → ℝ) (z t : ℝ) := risk g (z+t)

def ξ (ρ g : ℝ → ℝ) (z : ℝ) := ∫ y, ρ y * riskAt g z y

def remainder (ρ g : ℝ → ℝ) (b z t y : ℝ) :=
  denom ρ b t y * (err g z y - t*U t y/denom ρ b t y)^2 * phi y

theorem likelihood (t y : ℝ) : phi (y-t) / phi y = Real.exp (t*y-t^2/2) := by
  rw [shift_density, mul_div_cancel_right₀ _ (phi_pos y).ne']

theorem centered (g : ℝ → ℝ) (z t : ℝ) :
    E g z t = ∫ y, (err g z (t+y)-t)^2 * phi y := by
  unfold E risk riskAt err
  simp only [add_assoc, sub_sub]

theorem ξ_eq (ρ g : ℝ → ℝ) (z : ℝ) :
    ξ ρ g z = Gaussian.weighted (fun y ↦ ρ (y-z)) g z := by
  rw [Gaussian.weighted, ← integral_add_left_eq_self _ z, ξ]
  apply integral_congr_ae
  filter_upwards with y
  simp only [riskAt, err, add_sub_cancel_left]
  ring

variable {ρ g : ℝ → ℝ} {b z t : ℝ}

theorem slope_zero (hg : Estimator g) (z : ℝ) : deriv (E g z) 0 = AppendixA.slope g z := by
  have h := (hg.risk_diff (z+0)).comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add z)
  unfold E
  simpa only [Function.comp_def, add_zero, mul_one] using h.deriv

private theorem complete_square {d : ℝ} (hd : 0 < d) (u t x : ℝ) :
    d * (x-t*u/d)^2 = d*x^2 - 2*t*u*x + t^2*(u^2/d) := by
  field_simp
  ring

private theorem point (g ρ : ℝ → ℝ) (b z t y : ℝ) (hp : 0 < denom ρ b t y) :
    riskAt g (z+t) (y-t) - t*slopeAt g z y -
      (b*(ρ y * riskAt g z y) + t^2*(phi (y-t)-U t y ^ 2 / denom ρ b t y * phi y)) =
    remainder ρ g b z t y := by
  have he : err g (z+t) (y-t) = err g z y - t := by
    unfold err
    rw [show z+t+(y-t) = z+y by ring]
    ring
  rw [remainder, complete_square hp, riskAt, riskAt, slopeAt, he, shift_density]
  unfold denom U
  ring

/-- Equation (pooled-band). The observation weight, displacement and
coefficient are arbitrary, and positivity is only required almost everywhere. -/
theorem pooled_band (hg : Estimator g) (hm : Measurable ρ)
    (hw : ∀ y, 0 ≤ ρ y ∧ ρ y ≤ 1) (z t b : ℝ)
    (hp : ∀ᵐ y ∂volume, 0 < denom ρ b t y)
    (hi : Integrable (fun y ↦ U t y ^ 2 / denom ρ b t y * phi y) volume) :
    Integrable (remainder ρ g b z t) volume ∧
    0 ≤ (∫ y, remainder ρ g b z t y) ∧
    E g z t - t*deriv (E g z) 0 =
      b*ξ ρ g z + t^2*(1-loss ρ b t) + ∫ y, remainder ρ g b z t y := by
  have hx : Integrable (fun y ↦ ρ y * riskAt g z y) volume :=
    (hg.int_risk z).bdd_mul hm.aestronglyMeasurable (c := 1) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hw y).1]
      exact (hw y).2)
  have ha := hx.const_mul b
  have hb := ((Tail.int_phi.comp_sub_right t).sub hi).const_mul (t^2)
  have hc := (hg.int_risk (z+t)).comp_sub_right t
  have hd := (hg.int_slope z).const_mul t
  have he : ((fun y ↦ riskAt g (z+t) (y-t)) - (fun y ↦ t*slopeAt g z y)) -
      ((fun y ↦ b*(ρ y * riskAt g z y)) +
        (fun y ↦ t^2*(phi (y-t) - U t y^2 / denom ρ b t y * phi y))) =ᵐ[volume]
        remainder ρ g b z t := hp.mono fun y hy ↦ point g ρ b z t y hy
  refine ⟨((hc.sub hd).sub (ha.add hb)).congr he, ?_, ?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [hp] with y hy
    exact mul_nonneg (mul_nonneg hy.le (sq_nonneg _)) (phi_pos _).le
  simp only [Pi.sub_apply] at hb
  rw [slope_zero hg, ← integral_congr_ae he, integral_sub' (hc.sub hd) (ha.add hb),
    integral_sub' hc hd, integral_add' ha hb]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (Tail.int_phi.comp_sub_right t) hi,
    integral_sub_right_eq_self phi, phi_integral, integral_sub_right_eq_self]
  unfold E risk AppendixA.slope ξ loss
  ring

theorem weighted_bound (hg : Estimator g) (hm : Measurable ρ)
    (hw : ∀ y, 0 ≤ ρ y ∧ ρ y ≤ 1) (z t b : ℝ)
    (hp : ∀ᵐ y ∂volume, 0 < denom ρ b t y)
    (hi : Integrable (fun y ↦ U t y ^ 2 / denom ρ b t y * phi y) volume) :
    b * Gaussian.weighted (fun y ↦ ρ (y-z)) g z + t^2*(1-loss ρ b t) ≤
      E g z t - t*deriv (E g z) 0 := by
  obtain ⟨_,hn,he⟩ := pooled_band hg hm hw z t b hp hi
  rw [he, ← ξ_eq]
  exact le_add_of_nonneg_right hn

/-- Proposition 4.7. No stationarity or sign restriction on t is needed. -/
theorem translation (hg : Estimator g) (z : ℝ) (ht : t^2 ≤ 1/2) :
    t^2 - (t^2)^2 ≤ E g z t - t * deriv (E g z) 0 := by
  have ht' : t^2 < 2 := by linarith
  have he (y : ℝ) : denom (fun _ ↦ 0) 0 t y = baseD t y := by simp [denom, baseD]
  have hp : ∀ᵐ y ∂volume, 0 < denom (fun _ ↦ 0) 0 t y := ae_of_all _ fun y ↦ by
    rw [he]
    exact (Free.floor_pos ht' y).1.trans_le (Free.floor_pos ht' y).2
  have hi : Integrable (fun y ↦ U t y ^ 2 / denom (fun _ ↦ 0) 0 t y * phi y) volume := by
    simp_rw [he]
    exact free_integrable_sq ht'
  have hx := weighted_bound hg measurable_const (fun _ ↦ ⟨le_rfl,zero_le_one⟩) z t 0 hp hi
  have hl : loss (fun _ ↦ 0) 0 t = free t := by simp only [loss, free, he]
  rw [hl, zero_mul, zero_add] at hx
  linarith only [hx,mul_le_mul_of_nonneg_left (AppendixD.free_half (t := t) (by linarith)) (sq_nonneg t)]

theorem risk_translation (hg : Estimator g) (z : ℝ) (ht : t^2 ≤ 1/2) :
    t^2 - (t^2)^2 ≤ risk g (z+t) - t * deriv (risk g) z := by
  rw [(hg.risk_diff z).deriv, ← slope_zero hg]
  exact translation hg z ht

#print axioms MainPaper.Translation.pooled_band
#print axioms MainPaper.Translation.weighted_bound
#print axioms MainPaper.Translation.translation
#print axioms MainPaper.Translation.risk_translation
end MainPaper.Translation
