import CPrefix
import CExactGrid
import CZeroEdge
import CFiniteCredit

/-! From the geometry of one uncapped gap to the cached Bellman sweep. -/
noncomputable section
namespace GridTransfer.Exterior
open Bellman Bellman.Sweep
variable {V N : Type*} [Fintype N] {g : Graph V}
  {mass X : N → ℝ} {c : ℝ}

/-- An uncapped gap with zero overlap price. The interior and both exterior
charges use the same nodal weights. The two site nodes belong to vertices. -/
structure ZeroGap (g : Graph V) (mass X : N → ℝ) (c : ℝ) (x y : V) where
  C : ℝ
  a : ℝ
  l : ℝ
  u : ℝ
  v : ℝ
  r : ℝ
  P : N → ℝ
  Q : N → ℝ
  cap : c ≤ C
  lower : l ≤ u
  disjoint : u ≤ v
  upper : v ≤ r
  distinct : l < r
  far_left : ∀ i, u ≤ X i → c ≤ P i
  far_right : ∀ i, X i ≤ v → c ≤ Q i
  opposite_left : ∀ i, l < X i → X i < r → v ≤ X i → C ≤ P i
  opposite_right : ∀ i, l < X i → X i < r → X i ≤ u → C ≤ Q i
  interior : g.edge x y = ∑ i, mass i * gap C (P i) (Q i) c a l u v r (X i)
  outer_right : g.right x = ∑ i, mass i * right C (P i) c a l u (X i)
  outer_left : g.left y = ∑ i, mass i * left C (Q i) c a v r (X i)

theorem ZeroGap.factor {x y : V} (z : ZeroGap g mass X c x y) :
    g.edge x y = g.right x + g.left y - c * ∑ i, mass i := by
  rw [z.interior,z.outer_right,z.outer_left]
  exact zero_edge mass X z.P z.Q z.cap z.lower z.disjoint z.upper z.distinct
    z.far_left z.far_right z.opposite_left z.opposite_right z.a

/-- A running minimum is valid for the growing prefix of such gaps.
The other predecessor offers and the singleton stay in the update. -/
theorem zero_prefix_forward [DecidableEq V] (plan : g.Plan)
    (block rest : V → List V)
    (hg : Prefix.Growing plan.increasing block rest
      (fun x y => Nonempty (ZeroGap g mass X c x y)) [] plan.increasing.vertices) :
    Prefix.sweep g.forwardCosts g.right g.left g.node (c * ∑ i, mass i) block rest
      plan.increasing.vertices 0 none = g.fwd := by
  have hf (x y : V) (h : Nonempty (ZeroGap g mass X c x y)) :
      g.forwardCosts.step x y = g.right x + g.left y - c * (∑ i, mass i) + g.node y :=
    congrArg (· + g.node y) h.some.factor
  exact (Prefix.sweep_eq plan.increasing g.forwardCosts g.right g.left g.node
    (c * ∑ i, mass i) block rest hf hg 0).trans plan.forward_eq
end GridTransfer.Exterior
