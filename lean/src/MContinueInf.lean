import MContinuePoint
import MContinueTailCost
noncomputable section
namespace MainPaper.Continue
open MeasureTheory AppendixA AppendixD AppendixF
set_option maxHeartbeats 1400000

/-- The range over actions uses the order formulation of the upper endpoint.
The given bound may take either infinite value. -/
def offer (a : ℝ) (ν : Measure ℝ) (P : ℝ → ℝ → EReal) (r x t : ℝ) : ENNReal :=
  ENNReal.ofReal (a*(t-x)^2) + (max (P x t) (bEnd ν t r : EReal)).toENNReal

def envelope (a : ℝ) (μ ν : Measure ℝ) (P : ℝ → ℝ → EReal) (r x : ℝ) : ENNReal :=
  ⨅ t : {u : ℝ // Above μ u}, offer a ν P r x t

def stopping (a : ℝ) (μ ν H : Measure ℝ) (P : ℝ → ℝ → EReal) : ENNReal :=
  ⨅ r : {u : ℝ // 0 ≤ u}, ENNReal.ofReal r + ∫⁻ x, envelope a μ ν P r x ∂H

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g S : ℝ → ℝ} {a r t : ℝ} {P : ℝ → ℝ → EReal}

theorem offer_eq (hp : ν ≠ 0) (h₂ : Integrable (fun x => x^2) ν) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (P : ℝ → ℝ → EReal) (x t : ℝ) :
    (offer a ν P r x t : EReal) =
    (↑(a * (t-x)^2) : EReal) + max (P x t) (bEnd ν t r : EReal) := by
  have h : (0 : EReal) ≤ ↑(bEnd ν t r) := by exact_mod_cast bEnd_nonneg hp h₂ t hr
  rw [offer,EReal.coe_ennreal_add,EReal.coe_ennreal_ofReal,max_eq_left
    (mul_nonneg ha (sq_nonneg _)), EReal.coe_toENNReal (h.trans (le_max_right _ _))]

theorem stop_bound (a : ℝ) (h : Terminal μ ν) (h₂ : Integrable (fun x => x^2) μ)
    (hg : Measurable g) (hi : Integrable (plus μ g)) {H : Measure ℝ}
    (ho : ∀ᵐ x ∂H, Above μ (S x))
    (hl : ∀ᵐ x ∂H, P x (S x) ≤ (e g (S x) : EReal)) :
    stopping a μ ν H P ≤ tailCost a H S g + ENNReal.ofReal (Rplus μ g) := by
  have hr : 0 ≤ Rplus μ g := integral_nonneg (plus_pos _ _)
  rw [add_comm]
  refine iInf_le_of_le (⟨Rplus μ g,hr⟩ : {u : ℝ // 0 ≤ u}) (add_le_add le_rfl ?_)
  apply lintegral_mono_ae
  filter_upwards [ho,hl] with x hx hP
  refine iInf_le_of_le (⟨S x,hx⟩ : {u : ℝ // Above μ u}) (add_le_add le_rfl ?_)
  have he := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (point h h₂ hx hg hi)
  rw [EReal.coe_ennreal_ofReal,max_eq_left (bEnd_nonneg h.pos (h₂.mono_measure h.le) _ hr)] at he
  exact (EReal.toENNReal_le_toENNReal (max_le hP he)).trans EReal.toENNReal_coe.le

#print axioms stop_bound
end MainPaper.Continue
