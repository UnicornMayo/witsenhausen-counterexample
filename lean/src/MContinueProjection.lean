import MContinueRisk
import MContinueData

noncomputable section
namespace MainPaper.Continue
open MeasureTheory AppendixA AppendixD AppendixF MainPaper.Ordered MainPaper.Budget
set_option maxHeartbeats 1600000
variable {μ : Measure ℝ} {g : ℝ → ℝ} {t k : ℝ}

def raised (μ : Measure ℝ) (g : ℝ → ℝ) (y : ℝ) := max (g y) (Mix.g μ y)

theorem raised_excess (μ : Measure ℝ) (g : ℝ → ℝ) :
    excess μ (raised μ g) = plus μ g := by
  funext y
  unfold excess raised plus
  rcases le_total (g y) (Mix.g μ y) with h|h
  · rw [max_eq_right h,sub_self,max_eq_right (sub_nonpos.mpr h)]
  · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]

theorem raised_le (h : ∀ y, Mix.g μ y ≤ t) (g : ℝ → ℝ) (y : ℝ) :
    one (raised μ g) t y ≤ one g t y := by
  apply mul_le_mul_of_nonneg_left _ (phi_pos _).le
  unfold raised
  rcases le_total (g y) (Mix.g μ y) with hy|hy
  · rw [max_eq_right hy,sub_sq_comm (Mix.g μ y),sub_sq_comm (g y)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (h y)) (sub_le_sub_left hy _) 2
  · rw [max_eq_left hy]

variable [IsFiniteMeasure μ]
theorem projection (hp : μ ≠ 0) (h₂ : Integrable (fun x => x^2) μ)
    (h : ∀ y, Mix.g μ y ≤ t) (hg : Measurable g) (hi : Integrable (plus μ g))
    (ht : Integrable (one g t)) (hk : 0 < k) :
    costB μ t k ≤ Rplus μ g + k * AppendixA.risk g t := by
  have hm : Measurable (raised μ g) := hg.max (g_meas μ)
  have hi' := ht.mono_nonneg (one_meas hm t).aestronglyMeasurable
    (ae_of_all _ (one_pos _ _)) (ae_of_all _ (raised_le h g))
  have hL : Integrable (excess μ (raised μ g)) := by rw [raised_excess]; exact hi
  have hpw : ∀ i, Integrable (Budget.err (weights μ t) (targets μ t) i (raised μ g)) := by
    rintro (_|_)
    · exact hL
    · exact hi'
  have d := data hp h₂ t
  have hb := d.price_le (Binary.pair_nonneg zero_le_one hk.le) hpw
  rw [Binary.price_eq d zero_le_one hk.le,Fintype.sum_bool] at hb
  change Binary.harmonic _ _ 1 k ≤ k * (∫ y, one (raised μ g) t y) +
      1 * (∫ y, excess μ (raised μ g) y) at hb
  rw [raised_excess,one_mul,add_comm] at hb
  rw [costB_eq t hk,←one_integral]
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (integral_mono hi' ht (raised_le h g)) hk.le))

#print axioms projection
end MainPaper.Continue
