import MContinueBase
import MContinueData

/-! Terminal submeasures in Theorem 5.3. The discarded action measure may
be zero, so the proof integrates an inequality without dividing by its mass. -/
noncomputable section
namespace MainPaper.Continue
open MeasureTheory AppendixA AppendixD AppendixD.Bayes AppendixF MainPaper.Ordered
set_option maxHeartbeats 1500000

variable {μ ν : Measure ℝ} {t k : ℝ}

theorem Terminal.full_pos (h : Terminal μ ν) : μ ≠ 0 :=
  fun he => h.pos (le_antisymm (h.le.trans he.le) bot_le)

theorem Terminal.above (h : Terminal μ ν) (ht : Above μ t) : Above ν t :=
  fun x hx => ht x (Measure.support_mono h.le hx)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
theorem Terminal.density_le (h : Terminal μ ν) (y : ℝ) : Mix.p ν y ≤ Mix.p μ y :=
  integral_mono_measure h.le (Filter.Eventually.of_forall fun x => (lk_pos id y x).le)
    (lk_int measurable_id y)

theorem Terminal.mean_le (h : Terminal μ ν) (y : ℝ) : Mix.g μ y ≤ Mix.g ν y := by
  rw [Mix.g_eq, Mix.g_eq]
  have hbound : ∀ᵐ x ∂(μ - ν), id x ≤ Overlap.mean ν id y := by
    filter_upwards [Measure.support_mem_ae] with x hx
    refine Overlap.le_mean (Mix.mass h.pos) measurable_id ?_ y
    filter_upwards [Measure.support_mem_ae] with s hs using h.order x hx s hs
  have hrest := integral_mono_ae (Overlap.first_int (μ:=μ-ν) measurable_id y)
    ((lk_int (ν:=μ-ν) measurable_id y).const_mul (Overlap.mean ν id y))
    (hbound.mono fun x hx => mul_le_mul_of_nonneg_right hx (lk_pos _ _ _).le)
  rw [integral_const_mul] at hrest
  rw [← mul_le_mul_iff_left₀ (Overlap.pos (Mix.mass h.full_pos) measurable_id y),
    Overlap.mean_mul (Mix.mass h.full_pos) measurable_id, den,
    ← Measure.sub_add_cancel_of_le h.le,
    integral_add_measure (Overlap.first_int measurable_id _) (Overlap.first_int measurable_id _),
    integral_add_measure (lk_int measurable_id _) (lk_int measurable_id _), mul_add]
  exact add_le_add hrest (Overlap.mean_mul (Mix.mass h.pos) measurable_id y).symm.le

theorem Terminal.posterior (h : Terminal μ ν) (ht : Above μ t) (y : ℝ) :
    Mix.g μ y ≤ Mix.g ν y ∧ Mix.g ν y ≤ t := by
  refine ⟨h.mean_le y, ?_⟩
  rw [Mix.g_eq]
  refine Overlap.mean_le (Mix.mass h.pos) measurable_id ?_ y
  filter_upwards [Measure.support_mem_ae] with x hx using h.above ht x hx

private theorem harmonic_le {u v w x z : ℝ} (hu : 0 < u) (huv : u ≤ v) (hw : 0 < w)
    (hxz : x ≤ z) (hzt : z ≤ t) :
    u*w/(u+w) * (z-t)^2 ≤ v*w/(v+w) * (x-t)^2 := by
  have hv := hu.trans_le huv
  have hr : u*w/(u+w) ≤ v*w/(v+w) := by
    rw [div_le_div_iff₀ (add_pos hu hw) (add_pos hv hw)]
    linarith only [mul_le_mul_of_nonneg_right huv (sq_nonneg w)]
  rw [sub_sq_comm z t, sub_sq_comm x t]
  exact mul_le_mul hr (pow_le_pow_left₀ (sub_nonneg.mpr hzt) (sub_le_sub_left hxz t) 2)
    (sq_nonneg _) (by positivity)

theorem Terminal.price_point (h : Terminal μ ν) (ht : Above μ t) (hk : 0 < k) (y : ℝ) :
    Mix.p ν y * (k*phi (y-t)) / (Mix.p ν y + k*phi (y-t)) * (Mix.g ν y - t)^2 ≤
      Mix.p μ y * (k*phi (y-t)) / (Mix.p μ y + k*phi (y-t)) * (Mix.g μ y - t)^2 := by
  obtain ⟨h1,h2⟩ := h.posterior ht y
  exact harmonic_le (Mix.p_pos h.pos y) (h.density_le y) (mul_pos hk (phi_pos _)) h1 h2

theorem Terminal.harmonic_mono (h : Terminal μ ν)
    (hμ : Budget.Data (weights μ t) (targets μ t))
    (hν : Budget.Data (weights ν t) (targets ν t))
    (ht : Above μ t) (hk : 0 < k) :
    Budget.Binary.harmonic (weights ν t) (targets ν t) 1 k ≤
      Budget.Binary.harmonic (weights μ t) (targets μ t) 1 k := by
  refine integral_mono (Budget.Binary.harmonic_int hν zero_le_one hk.le)
    (Budget.Binary.harmonic_int hμ zero_le_one hk.le) fun y => ?_
  simpa only [one_mul, weights, targets] using h.price_point ht hk y

/-- Replacing the full retained measure by any terminal submeasure
lowers the overlap penalty against a higher action. -/
theorem costB_mono (h : Terminal μ ν) (h₂ : Integrable (fun x => x^2) μ)
    {t k : ℝ} (ht : Above μ t) (hk : 0 < k) : costB ν t k ≤ costB μ t k := by
  rw [costB_eq t hk, costB_eq t hk]
  exact h.harmonic_mono (data h.full_pos h₂ t) (data h.pos (h₂.mono_measure h.le) t) ht hk

#print axioms costB_mono
#print axioms Terminal.harmonic_mono
#print axioms Terminal.full_pos
#print axioms Terminal.above
#print axioms Terminal.density_le
#print axioms Terminal.mean_le
#print axioms Terminal.posterior
#print axioms Terminal.price_point
end MainPaper.Continue
