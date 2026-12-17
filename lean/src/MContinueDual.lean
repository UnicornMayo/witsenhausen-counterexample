import MContinueData

/-! The error budget in Theorem 5.3. A single positive trial at a suitable
weight excludes any proposed negative upper bound on the dual prices. -/
noncomputable section
namespace MainPaper.Continue
open MeasureTheory MainPaper.Budget

/-- A positive reciprocal weight suffices to detect every negative upper
bound, even when the budget is zero. -/
theorem upper_nonneg {A : ℝ → ℝ} {r q : ℝ} (hr : 0 ≤ r)
    (hn : ∀ k : ℝ, 0 < k → 0 ≤ A k) (hu : ∀ k : ℝ, 0 < k → (A k - r) / k ≤ q) :
    0 ≤ q := by
  by_contra! hq
  let k := (r + 1) / (-q)
  have hk : 0 < k := div_pos (by linarith) (by linarith)
  have he : (-q)*k = r + 1 := mul_div_cancel₀ _ (by linarith)
  have hb := (div_le_iff₀ hk).mp (hu k hk)
  linarith only [hn k hk, he, hb]

/-- Positive weights (1,k) give exactly the same budget dual as (s,1) for
s ≥ 0. No attainment of the dual supremum is assumed. -/
theorem positive_weights {l h : Bool → ℝ → ℝ} (d : Data l h) {r : ℝ} (hr : 0 ≤ r)
    {A : ℝ → ℝ} (ha : ∀ k : ℝ, 0 < k → A k = Binary.harmonic l h 1 k) :
    let P := {v : ℝ | ∃ k : ℝ, 0 < k ∧ v = (A k - r) / k}
    IsLeast (Binary.attainable l h r) (sSup P) ∧ IsLUB P (sSup P) := by
  intro P
  have hn (k : ℝ) (hk : 0 < k) : 0 ≤ A k := by
    rw [ha k hk, Binary.harmonic]
    apply integral_nonneg
    intro y
    have h₀ := d.pos false y
    have h₁ := d.pos true y
    positivity
  have hs (k : ℝ) (hk : 0 < k) :
      (A k - r) / k = Binary.harmonic l h k⁻¹ 1 - k⁻¹*r := by
    rw [ha k hk, div_eq_inv_mul, mul_sub, ← Binary.scale, mul_one, inv_mul_cancel₀ hk.ne']
  obtain ⟨hmin,hlub⟩ := Binary.error_budget d hr
  have hP : IsLUB P (sSup (Binary.dual l h r)) := by
    constructor
    · rintro _ ⟨k,hk,rfl⟩
      exact hlub.1 ⟨k⁻¹, (inv_pos.mpr hk).le, hs k hk⟩
    · intro q hq
      have hu (k : ℝ) (hk : 0 < k) : (A k - r) / k ≤ q := hq ⟨k,hk,rfl⟩
      apply hlub.2
      rintro _ ⟨s,hs',rfl⟩
      rcases hs'.eq_or_lt with he|he
      · rw [← he, Binary.price_omit_left, zero_mul, sub_zero]
        exact upper_nonneg hr hn hu
      have hk := inv_pos.mpr he
      have hb := hu s⁻¹ hk
      rw [hs _ hk, inv_inv] at hb
      exact hb
  rw [hP.csSup_eq (show P.Nonempty from ⟨_,1,zero_lt_one,rfl⟩)]
  exact ⟨hmin,hP⟩

#print axioms positive_weights

/-- Exact right-hand estimation risk at fixed terminal error budget,
including the zero budget. No assumption on the position of t is needed. -/
theorem end_min {μ : Measure ℝ} [IsFiniteMeasure μ] (hp : μ ≠ 0)
    (h₂ : Integrable (fun x => x^2) μ) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsLeast (Binary.attainable (weights μ t) (targets μ t) r) (bEnd μ t r) ∧
    IsLUB (prices μ t r) (bEnd μ t r) :=
  positive_weights (A := costB μ t) (data hp h₂ t) hr (fun _ hk => costB_eq (μ := μ) t hk)

#print axioms end_min
end MainPaper.Continue
