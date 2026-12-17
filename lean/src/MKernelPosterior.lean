import MKernelBase
import MKernelGrowth

/-! Proposition 2.2. Calculate the conditional Hermite kernel using the
posterior first moment and variance, then pool by observation density. -/
noncomputable section
namespace MainPaper.Kernel
open MeasureTheory AppendixA AppendixD.Bayes AppendixE.Series AppendixF
set_option maxHeartbeats 1800000

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem post_integral (hp : μ ≠ 0) (j : ℕ) (s y : ℝ) :
    post μ j s y =
      ∫ w, L j (w-s) (y-s) ∂posterior ((μ Set.univ)⁻¹ • μ) id y := by
  have : NeZero μ := ⟨hp⟩
  have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) := isProbabilityMeasureSMul
  have hc := inv_ne_zero (ENNReal.toReal_pos (Mix.mass hp).ne' (measure_lt_top μ Set.univ).ne).ne'
  rw [posterior_integral measurable_id]
  simp only [post, Mix.p, den, lk, id_eq, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, mul_div_mul_left _ _ hc]

private theorem L_expand (j : ℕ) (s y : ℝ) :
    (fun w => L j (w-s) (y-s)) =
      (fun w => (id w-s)*(id w-s-(y-s))*H j (y-s) - (id w-s)*deriv (H j) (y-s)) := by
  funext w
  simp only [L, id_eq]
  ring

private theorem integrable_L (η : Measure ℝ) [IsProbabilityMeasure η] (j : ℕ) (s y : ℝ) :
    Integrable (fun w => L j (w-s) (y-s)) (posterior η id y) := by
  have := post_prob (ν:=η) measurable_id y
  have h₁ := (post_1 (ν:=η) measurable_id y).sub (integrable_const s)
  have h₂ := (fitted η measurable_id).integrable_moment y s (y-s)
  rw [L_expand]
  exact (h₂.mul_const _).sub (h₁.mul_const _)

theorem post_integrand_int (hp : μ ≠ 0) (j : ℕ) (s y : ℝ) :
    Integrable (fun w => phi (y-w) * L j (w-s) (y-s)) μ := by
  have : NeZero μ := ⟨hp⟩
  have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) := isProbabilityMeasureSMul
  apply integrable_average.mp
  exact weighted_int measurable_id y (integrable_L _ j s y)

theorem post_add (hp : μ ≠ 0) (hq : ν ≠ 0) (j : ℕ) (s y : ℝ) :
    post (μ+ν) j s y = (Mix.p μ y * post μ j s y + Mix.p ν y * post ν j s y) /
      (Mix.p μ y + Mix.p ν y) := by
  have hd : Mix.p (μ+ν) y = Mix.p μ y + Mix.p ν y :=
    integral_add_measure (lk_int measurable_id y) (lk_int measurable_id y)
  unfold post
  rw [hd, integral_add_measure (post_integrand_int hp j s y) (post_integrand_int hq j s y),
    mul_div_cancel₀ _ (Mix.p_pos hp y).ne', mul_div_cancel₀ _ (Mix.p_pos hq y).ne']

private theorem formula_prob (η : Measure ℝ) [IsProbabilityMeasure η] (j : ℕ) (s y : ℝ) :
    (∫ w, L j (w-s) (y-s) ∂posterior η id y) =
      (deriv (fit η id) y + fit η id y * (fit η id y - y) - s * (fit η id y - y)) * H j (y-s)
      - (fit η id y - s) * deriv (H j) (y-s) := by
  have := post_prob (ν:=η) measurable_id y
  have hi := post_1 (ν:=η) measurable_id y
  have h₁ : Integrable (fun w => id w-s) (posterior η id y) := hi.sub (integrable_const s)
  have h₂ := (fitted η measurable_id).integrable_moment y s (y-s)
  have hk := fit_kernel (ν:=η) measurable_id s (y-s) (y-s)
  rw [kernel, add_sub_cancel] at hk
  rw [L_expand, integral_sub (h₂.mul_const (H j (y-s))) (h₁.mul_const (deriv (H j) (y-s))),
    integral_mul_const, integral_mul_const, hk, (fit_score (ν:=η) measurable_id y).deriv,
    integral_sub hi (integrable_const s), integral_const, probReal_univ, one_smul]
  unfold fit
  ring

theorem post_formula (hp : μ ≠ 0) (j : ℕ) (s y : ℝ) :
    post μ j s y = (A μ y - s * B μ y) * H j (y-s) -
      (Mix.g μ y-s) * deriv (H j) (y-s) := by
  have : NeZero μ := ⟨hp⟩
  have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) := isProbabilityMeasureSMul
  rw [post_integral hp, A, B, norm_fit hp]
  exact formula_prob _ j s y

#print axioms post_formula
#print axioms post_integral
#print axioms post_integrand_int
#print axioms post_add
end MainPaper.Kernel
