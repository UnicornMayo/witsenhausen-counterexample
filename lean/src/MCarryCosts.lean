import MCarryRefit
import MCarryRows

/-! The objective in rank coordinates, before and after refitting. -/
noncomputable section
namespace MainPaper.Carry
open MeasureTheory AppendixA AppendixF MainPaper.Ordered
set_option maxHeartbeats 1400000

def profile (a : ℝ) (g : ℝ → ℝ) (s : ℝ) := a*s^2 + risk g s

def J (a : ℝ) (Q T : ℝ → ℝ) :=
  a * (∫ u, (T u - Q u)^2 ∂R) + GaRisk (R.map T)

variable {Q T g : ℝ → ℝ}

private theorem cost_expand (a : ℝ) :
    cost Q T (profile a g) a = fun u ↦ a * (T u - Q u)^2 + risk g (T u) := by
  funext u
  unfold cost profile
  ring

private theorem law_risk_int (hT : Measurable T) (h₂ : MemLp T 2 R) (hg : Estimator g) :
    Integrable (risk g) (R.map T) := by
  have hm : Integrable (fun s ↦ s^2) (R.map T) :=
    (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      hT.aemeasurable).mpr h₂.integrable_sq
  exact (Mix.joint_risk hg hm).risk_int

theorem cost_int (a : ℝ) (hQ : MemLp Q 2 R) (hT : Measurable T) (h₂ : MemLp T 2 R)
    (hg : Estimator g) : Integrable (cost Q T (profile a g) a) R := by
  rw [cost_expand]
  exact ((h₂.sub hQ).integrable_sq.const_mul a).add
    ((law_risk_int hT h₂ hg).comp_measurable hT)

theorem cost_fixed (a : ℝ) (hQ : MemLp Q 2 R) (hT : Measurable T) (h₂ : MemLp T 2 R)
    (hg : Estimator g) :
    (∫ u, cost Q T (profile a g) a u ∂R) =
      a * (∫ u, (T u - Q u)^2 ∂R) + ∫ s, risk g s ∂R.map T := by
  have hc : Integrable (fun u ↦ a * (T u - Q u)^2) R := (h₂.sub hQ).integrable_sq.const_mul a
  have hi := law_risk_int hT h₂ hg
  have hr : Integrable (fun u ↦ risk g (T u)) R := hi.comp_measurable hT
  rw [cost_expand, integral_add hc hr, integral_const_mul,
    integral_map hT.aemeasurable hi.aestronglyMeasurable]

theorem cost_original (a : ℝ) (hQ : MemLp Q 2 R) (hT : Measurable T) (h₂ : MemLp T 2 R) :
    (∫ u, cost Q T (profile a (Mix.g (R.map T))) a u ∂R) = J a Q T :=
  cost_fixed a hQ hT h₂ (Mix.estimator (law_ne hT))

theorem cost_moved (D : Shift) (a : ℝ) (hQ : MemLp Q 2 R) (hT : Measurable T) (h₂ : MemLp T 2 R) :
    (∫ u, cost Q (T ∘ D.v.symm) (profile a (Mix.g (R.map T))) a u ∂R) =
      J a Q (T ∘ D.v.symm) + ∫ y, (Uchange D T y)^2 / Mix.p (R.map (T ∘ D.v.symm)) y := by
  rw [cost_fixed a hQ (hT.comp D.v.symm.continuous.measurable) (moved_sq D hT h₂)
      (Mix.estimator (law_ne hT)), refitting D hT h₂, ← add_assoc]
  rfl

#print axioms MainPaper.Carry.cost_int
#print axioms MainPaper.Carry.cost_fixed
#print axioms MainPaper.Carry.cost_original
#print axioms MainPaper.Carry.cost_moved
end MainPaper.Carry
