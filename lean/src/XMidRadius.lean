import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Appendix E.12. A positive strictly convex radius with Lipschitz constant
less than one suffices, even when the radius has corners. Both the spacing
at a departure and the spacing at a midpoint are fixed points. -/
noncomputable section
namespace WitsExt
open Set NNReal
set_option maxHeartbeats 1500000

structure Radius where
  R : ℝ → ℝ
  κ : ℝ
  nonneg : 0 ≤ κ
  small : κ < 1
  pos : ∀ x, 0 < R x
  lip : ∀ x y, |R x - R y| ≤ κ * |x - y|
  strict : StrictConvexOn ℝ univ R

namespace Radius

/-- The smooth assumptions used for matching reference intervals in the paper. -/
def ofDerivatives (R : ℝ → ℝ) (κ : ℝ) (hR : Differentiable ℝ R)
    (hp : ∀ x, 0 < R x) (h₁ : ∀ x, |deriv R x| ≤ κ)
    (h₂ : ∀ x, 0 < deriv (deriv R) x) (hk : κ < 1) : Radius where
  R := R
  κ := κ
  nonneg := (abs_nonneg _).trans (h₁ 0)
  small := hk
  pos := hp
  lip x y := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hR t) (fun t _ => by rw [Real.norm_eq_abs]; exact h₁ t)
      (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ y) (mem_univ x) (C:=κ)
    simpa only [Real.norm_eq_abs] using h
  strict := strictConvexOn_univ_of_deriv2_pos hR.continuous h₂

variable (r : Radius)

def fromStart (z d : ℝ) := r.R z + r.R (-z-d)
def fromMid (m d : ℝ) := r.R (m-d/2) + r.R (-m-d/2)
def bound : ℝ≥0 := ⟨r.κ, r.nonneg⟩

theorem start_contraction (z : ℝ) : ContractingWith r.bound (r.fromStart z) := by
  refine ⟨r.small, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  unfold fromStart
  rw [add_sub_add_left_eq_sub]
  apply (r.lip _ _).trans
  rw [show -z-x-(-z-y) = -(x-y) by ring, abs_neg]
  exact le_rfl

theorem mid_contraction (m : ℝ) : ContractingWith r.bound (r.fromMid m) := by
  refine ⟨r.small, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  change |r.fromMid m x-r.fromMid m y| ≤ r.κ * |x-y|
  unfold fromMid
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (r.lip _ _) (r.lip _ _)).trans
  rw [show m-x/2-(m-y/2) = -(x-y)/2 by ring,
      show -m-x/2-(-m-y/2) = -(x-y)/2 by ring, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

def delta (z : ℝ) := ContractingWith.fixedPoint _ (r.start_contraction z)
def succ (z : ℝ) := z + r.delta z
def ref (m : ℝ) := ContractingWith.fixedPoint _ (r.mid_contraction m)

theorem delta_eq (z : ℝ) : r.delta z = r.fromStart z (r.delta z) :=
  (r.start_contraction z).fixedPoint_isFixedPt.eq.symm

theorem ref_eq (m : ℝ) : r.ref m = r.fromMid m (r.ref m) :=
  (r.mid_contraction m).fixedPoint_isFixedPt.eq.symm

theorem delta_unique {z d : ℝ} (h : d = r.fromStart z d) : d = r.delta z :=
  (r.start_contraction z).fixedPoint_unique h.symm

theorem ref_unique {m d : ℝ} (h : d = r.fromMid m d) : d = r.ref m :=
  (r.mid_contraction m).fixedPoint_unique h.symm

theorem delta_pos (z : ℝ) : 0 < r.delta z :=
  (r.delta_eq z).symm ▸ add_pos (r.pos z) (r.pos (-z - r.delta z))

theorem ref_pos (m : ℝ) : 0 < r.ref m := by
  rw [r.ref_eq m]
  exact add_pos (r.pos _) (r.pos _)

theorem successor (z : ℝ) : z < r.succ z ∧ r.succ z - r.R (-r.succ z) = z + r.R z := by
  have h := r.delta_eq z
  unfold fromStart at h
  unfold succ
  rw [show -(z+r.delta z) = -z-r.delta z by ring]
  exact ⟨by linarith [r.delta_pos z], by linarith⟩

theorem succ_unique {z y : ℝ} (h : y - r.R (-y) = z + r.R z) : y = r.succ z := by
  have hh : y-z = r.delta z := by
    apply r.delta_unique
    unfold fromStart
    rw [show -z-(y-z) = -y by ring]
    linarith
  unfold succ
  linarith

theorem reflect (z : ℝ) : r.succ (-r.succ z) = -z := by
  symm
  apply r.succ_unique
  rw [neg_neg]
  linarith [(r.successor z).2]

theorem midpoint (z : ℝ) : r.ref (z+r.delta z/2) = r.delta z := by
  symm
  apply r.ref_unique
  unfold fromMid
  rw [show z+r.delta z/2-r.delta z/2=z by ring,
      show -(z+r.delta z/2)-r.delta z/2 = -z-r.delta z by ring]
  exact r.delta_eq z

theorem onto (m : ℝ) : ∃ z, z + r.delta z/2 = m := by
  have h : r.ref m = r.delta (m-r.ref m/2) := by
    apply r.delta_unique
    unfold fromStart
    rw [show -(m-r.ref m/2)-r.ref m = -m-r.ref m/2 by ring]
    exact r.ref_eq m
  exact ⟨m-r.ref m/2, by rw [← h]; ring⟩

theorem even (m : ℝ) : r.ref (-m) = r.ref m := by
  symm
  apply r.ref_unique
  unfold fromMid
  rw [neg_neg, add_comm]
  exact r.ref_eq m

end Radius
end WitsExt
