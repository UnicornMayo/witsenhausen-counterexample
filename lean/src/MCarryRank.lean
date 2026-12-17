import MCarryFubini
import MCarryCosts
import MCarryChange

noncomputable section
namespace MainPaper.Carry
open MeasureTheory Set AppendixA AppendixF
set_option maxHeartbeats 1500000
variable {Q T : ℝ → ℝ} {a : ℝ}

structure RankPolicy (Q T : ℝ → ℝ) (a : ℝ) extends
    Best Q T (profile a (Mix.g (R.map T))) a where
  state : MemLp Q 2 R
  signal : Measurable T
  second : MemLp T 2 R

def increase (Q T : ℝ → ℝ) (a : ℝ) (D : Shift) :=
  2*a * ∫ u in U, area Q (D.v u) u ∂dT T

def saving (T : ℝ → ℝ) (D : Shift) :=
  ∫ y, (Uchange D T y)^2 / Mix.p (R.map (T ∘ D.v.symm)) y

theorem dT_restrict (T : ℝ → ℝ) : (dT T).restrict U = dT T :=
  Measure.restrict_restrict_of_subset (Set.Subset.refl _)

namespace RankPolicy
variable (b : RankPolicy Q T a) (D : Shift)
include b

theorem transport :
    Integrable (fun u => area Q (D.v u) u) (dT T) ∧
    (∫ x, cost Q (T ∘ D.v.symm) (profile a (Mix.g (R.map T))) a x ∂R) - J a Q T =
      increase Q T a D := by
  have hg := Mix.estimator (law_ne b.signal)
  have hi := cost_int a b.state b.signal b.second hg
  have hj := cost_int a b.state (b.signal.comp D.v.symm.continuous.measurable)
    (moved_sq D b.signal b.second) hg
  have h := b.toBest.fixed D hi hj
  rw [cost_original a b.state b.signal b.second] at h
  rw [increase,dT_restrict]
  exact h

theorem carry :
    J a Q (T ∘ D.v.symm) - J a Q T = increase Q T a D - saving T D := by
  have h := (b.transport D).2
  rw [cost_moved D a b.state b.signal b.second] at h
  unfold saving
  linarith only [h]

theorem jump {u : ℝ} (hu : u ∈ U) :
    2*a * (∫ t in ({u} : Set ℝ), area Q (D.v t) t ∂dT T) =
      2*a * (T u - Function.leftLim T u) * area Q (D.v u) u :=
  b.toBest.jump D hu
#print axioms carry
#print axioms jump
end RankPolicy
end MainPaper.Carry
