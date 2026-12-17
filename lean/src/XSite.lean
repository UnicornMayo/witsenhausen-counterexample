import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Function
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Appendix A. The hypograph formulation includes the case where the
infimum is minus infinity. We use a real-valued envelope only at marks
where the family of lower risk bounds has a finite lower bound. -/
noncomputable section
namespace WitsExt.Site
open Set
set_option maxHeartbeats 1600000

structure Data where
  a : ℝ
  positive : 0 < a
  T : ℝ
  extent : 0 ≤ T
  L : ℝ
  τ : ℝ → ℝ
  W : ℝ → ℝ → ℝ

namespace Data
variable (d : Data)

def FiniteAt (ξ : ℝ) := BddBelow ((fun t => d.W t ξ) '' Icc 0 d.T)
def trial (z ξ x t : ℝ) := d.W t ξ - 2*d.a*|x-z+d.τ z| *t
def price (z ξ x : ℝ) := d.a*(x-z)^2 +
  min d.L (sInf (d.trial z ξ x '' Icc 0 d.T))

/-- All real lower certificates for the infimum, including its cap. -/
def Below (z ξ x p : ℝ) : Prop :=
  p - d.a*(x-z)^2 ≤ d.L ∧ ∀ t ∈ Icc 0 d.T,
    p - d.a*(x-z)^2 ≤ d.trial z ξ x t

variable {d} {x z p ξ : ℝ}
theorem bounded (hb : d.FiniteAt ξ) (z x : ℝ) :
    BddBelow (d.trial z ξ x '' Icc 0 d.T) := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨b - 2*d.a*|x-z+d.τ z| *d.T,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact sub_le_sub (hb (mem_image_of_mem _ ht))
    (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (mul_nonneg (by norm_num) d.positive.le) (abs_nonneg _)))

theorem below_iff (hb : d.FiniteAt ξ) :
    d.Below z ξ x p ↔ p ≤ d.price z ξ x := by
  rw [Below,price,add_comm,←sub_le_iff_le_add,le_min_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_,fun h t ht => ?_⟩
  · refine le_csInf (s := d.trial z ξ x '' Icc 0 d.T) ⟨d.trial z ξ x 0,0,⟨le_rfl,d.extent⟩,rfl⟩ ?_
    rintro _ ⟨t,ht,rfl⟩
    exact h t ht
  · exact h.trans (csInf_le (bounded hb z x) (mem_image_of_mem _ ht))

theorem self_below (hb : d.FiniteAt ξ) : d.Below z ξ x (d.price z ξ x) :=
  (below_iff hb).mpr le_rfl

/-- A displacement certificate, independent of whether an infimum is attained. -/
theorem Below.action (hp : d.Below z ξ x p) {u r slope : ℝ}
    (hs : slope = -2*d.a*d.τ z) (hu : |u| ≤ d.T)
    (hw : d.W |u| ξ ≤ r - u*slope + d.a*u^2) :
    p ≤ d.a*(x-(z+u))^2 + r := by
  have ht := hp.2 |u| ⟨abs_nonneg _,hu⟩
  unfold trial at ht
  have ha := le_abs_self ((x-z+d.τ z)*u)
  rw [abs_mul] at ha
  rw [hs] at hw
  linarith only [ht,hw,mul_le_mul_of_nonneg_left ha d.positive.le]

/-- Equation (localsite) for any minimizing action satisfying the local test.
The only use of minimality is that this action realizes H(x). -/
theorem local_cost {e : ℝ → ℝ} {s C H slope d₀ : ℝ} (hb : d.FiniteAt ξ)
    (hs : slope = -2*d.a*d.τ z) (hm : H = d.a*(x-s)^2 + e s)
    (hd : |s-z| ≤ d₀)
    (test : H < C → |s-z| ≤ d₀ → |s-z| ≤ d.T ∧
      d.W |s-z| ξ ≤ e (z+(s-z)) - (s-z)*slope + d.a*(s-z)^2) :
    min C (d.price z ξ x) ≤ H := by
  rcases lt_or_ge H C with h|h
  · obtain ⟨hu,hw⟩ := test h hd
    have hx := (self_below (z:=z) (x:=x) hb).action hs hu hw
    rw [add_sub_cancel] at hx
    exact min_le_of_right_le (hx.trans_eq hm.symm)
  exact min_le_of_left_le h

#print axioms below_iff
#print axioms local_cost
end Data
end WitsExt.Site
