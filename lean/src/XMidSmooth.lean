import XMidLaw
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Matching endpoints of the reference intervals. -/
noncomputable section
namespace WitsExt
open Set
set_option maxHeartbeats 1500000

namespace Radius
variable (r : Radius)

def right (x : ℝ) := x + r.R x
def left (x : ℝ) := x - r.R (-x)

theorem right_increases : StrictMono r.right := by
  intro x y h
  have hh := (abs_le.mp (r.lip y x)).1
  rw [abs_of_pos (sub_pos.mpr h)] at hh
  unfold right
  linarith only [hh,mul_lt_mul_of_pos_right r.small (sub_pos.mpr h)]

theorem left_increases : StrictMono r.left := by
  intro x y h
  have hh := r.right_increases (neg_lt_neg h)
  unfold left
  unfold right at hh
  linarith

theorem right_onto : Function.Surjective r.right := by
  intro y
  let f : ℝ → ℝ := fun x => y - r.R x
  have hc : ContractingWith r.bound f := by
    refine ⟨r.small, LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    rw [Real.dist_eq,Real.dist_eq]
    dsimp [f]
    rw [show y-r.R a-(y-r.R b) = -(r.R a-r.R b) by ring,abs_neg]
    exact r.lip a b
  let x := ContractingWith.fixedPoint _ hc
  have hx : y-r.R x = x := hc.fixedPoint_isFixedPt.eq
  exact ⟨x, by unfold right; linarith⟩

theorem left_onto : Function.Surjective r.left := by
  intro y
  obtain ⟨x,hx⟩ := r.right_onto (-y)
  unfold right at hx
  exact ⟨-x, by unfold left; rw [neg_neg]; linarith⟩

theorem matching : ∃! N : ℝ → ℝ, ∀ z, r.left (N z) = r.right z :=
  ⟨r.succ,fun z => (r.successor z).2,fun _ h => funext (fun z => r.succ_unique (h z))⟩

theorem succ_increases : StrictMono r.succ := by
  intro x y h
  apply r.left_increases.lt_iff_lt.mp
  change r.succ x - r.R (-r.succ x) < r.succ y - r.R (-r.succ y)
  rw [(r.successor x).2,(r.successor y).2]
  exact r.right_increases h

theorem succ_onto : Function.Surjective r.succ := by
  intro y
  refine ⟨-r.succ (-y),?_⟩
  rw [r.reflect,neg_neg]

theorem midpoint_bijection :
    StrictMono (fun z => (z + r.succ z)/2) ∧
    Function.Surjective (fun z => (z + r.succ z)/2) := by
  constructor
  · intro x y h
    dsimp
    linarith only [h,r.succ_increases h]
  · intro m
    obtain ⟨z,hz⟩ := r.onto m
    refine ⟨z,?_⟩
    dsimp [succ]
    linarith

theorem shape : StrictConvexOn ℝ univ r.succ := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hn a b ha hb h
  have he := r.delta_strict.2 (mem_univ x) (mem_univ y) hn ha hb h
  simp only [smul_eq_mul,succ] at he ⊢
  linarith

end Radius

/-- Corollary E.12 with the manuscript's C² hypotheses. The estimate
for d compares an actual spacing to the reference at its actual midpoint. -/
theorem cor_mid_law (R N : ℝ → ℝ) (κ : ℝ) (hR : ContDiff ℝ 2 R)
    (hp : ∀ x, 0 < R x) (h₂ : ∀ x, 0 < deriv (deriv R) x)
    (h₁ : ∀ x, |deriv R x| ≤ κ) (hk : κ < 1)
    (hN : ∀ z, N z - R (-N z) = z + R z) :
    ∃ D : ℝ → ℝ, (∀ z, D ((z+N z)/2) = N z-z) ∧
      (∀ f : ℝ → ℝ, (∀ z, f ((z+N z)/2) = N z-z) → f = D) ∧
      (∀ m, D (-m) = D m) ∧ StrictConvexOn ℝ univ D ∧
      (∀ x y, |D x-D y| ≤ 2*κ*|x-y|) ∧
      (∀ z d, |d-D (z+d/2)| ≤ (1+κ)*|d-(N z-z)|) := by
  let r := Radius.ofDerivatives R κ (hR.differentiable (by norm_num)) hp h₁ h₂ hk
  have h : N = r.succ := funext fun z => r.succ_unique (hN z)
  rw [h]
  refine ⟨r.ref,r.law,fun _ hh => r.law_unique hh,r.even,r.ref_strict,r.ref_lip,?_⟩
  intro z d
  rw [show r.succ z-z=r.delta z by unfold Radius.succ; ring]
  exact r.comparison z d

#print axioms Radius.matching
#print axioms Radius.midpoint_bijection
#print axioms Radius.shape
#print axioms cor_mid_law
end WitsExt
