import MContinueProjection
import MContinueOrder
import MContinueMinimum
noncomputable section
namespace MainPaper.Continue
open MeasureTheory AppendixA AppendixD AppendixF
set_option maxHeartbeats 1500000
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {t r k : ℝ} {g : ℝ → ℝ}

theorem bEnd_nonneg (hp : ν ≠ 0) (h₂ : Integrable (fun x => x^2) ν) (t : ℝ) (hr : 0 ≤ r) :
    0 ≤ bEnd ν t r := by
  obtain ⟨g,_,_,_,he⟩ := (end_min hp h₂ t hr).1.1
  change bEnd ν t r = ∫ y, one g t y at he
  exact he.symm ▸ integral_nonneg (one_pos g t)

theorem tail_projection (h : Terminal μ ν) (h₂ : Integrable (fun x => x^2) μ)
    (ht : Above μ t) (hg : Measurable g) (hi : Integrable (plus μ g))
    (he : Integrable (one g t)) (hk : 0 < k) :
    costB ν t k ≤ costB μ t k ∧ costB μ t k ≤ Rplus μ g + k * risk g t :=
  ⟨costB_mono h h₂ ht hk,
    projection h.full_pos h₂ (fun y => (h.posterior ht y).1.trans (h.posterior ht y).2)
      hg hi he hk⟩

theorem point_real (h : Terminal μ ν) (h₂ : Integrable (fun x => x^2) μ)
    (ht : Above μ t) (hg : Measurable g) (hi : Integrable (plus μ g))
    (he : Integrable (one g t)) : bEnd ν t (Rplus μ g) ≤ risk g t := by
  have hr : 0 ≤ Rplus μ g := integral_nonneg (plus_pos _ _)
  apply (end_min h.pos (h₂.mono_measure h.le) t hr).2.2
  rintro _ ⟨k,hk,rfl⟩
  rw [div_le_iff₀ hk]
  obtain ⟨h₁,h₂'⟩ := tail_projection h h₂ ht hg hi he hk
  linarith only [h₁,h₂']

theorem point (h : Terminal μ ν) (h₂ : Integrable (fun x => x^2) μ)
    (ht : Above μ t) (hg : Measurable g) (hi : Integrable (plus μ g)) :
    ENNReal.ofReal (bEnd ν t (Rplus μ g)) ≤ e g t := by
  by_cases he : e g t = ⊤
  · rw [he]; exact le_top
  have hi' := one_int hg he
  rw [e_real hi']
  exact ENNReal.ofReal_le_ofReal (point_real h h₂ ht hg hi hi')
#print axioms point
end MainPaper.Continue
