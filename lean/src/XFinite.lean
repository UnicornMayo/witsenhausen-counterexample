import APrice
import Mathlib.Topology.Semicontinuity.Basic

/-! The real infimum in Lemma A.1. Boundedness in the displacement
variable is independent of the linear cost and is automatic for both
polynomials used in the paper. -/
noncomputable section
namespace WitsExt.SiteFinite
open Set
variable {T : ℝ} {f : ℝ → ℝ}

theorem bdd_linear (c : ℝ) (h : BddBelow (f '' Icc 0 T)) :
    BddBelow ((fun t => f t - c * t) '' Icc 0 T) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b - |c| * T, ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have hc : c * t ≤ |c| * T :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg c))
  exact sub_le_sub (hb ⟨t,ht,rfl⟩) hc

theorem bdd_linear_iff (T c : ℝ) (f : ℝ → ℝ) :
    BddBelow ((fun t => f t - c * t) '' Icc 0 T) ↔ BddBelow (f '' Icc 0 T) := by
  refine ⟨fun h => ?_, bdd_linear c⟩
  simpa only [neg_mul,sub_neg_eq_add,sub_add_cancel] using bdd_linear (-c) h

/-- The weakest pointwise condition for the real infimum in (local site).
The coefficient c can be any real number, in particular 2a|x-z+τ(z)|. -/
theorem finite_iff (hT : 0 ≤ T) (c : ℝ) (f : ℝ → ℝ) :
    IsGLB ((fun t => f t - c * t) '' Icc 0 T)
      (sInf ((fun t => f t - c * t) '' Icc 0 T)) ↔ BddBelow (f '' Icc 0 T) := by
  constructor
  · intro h
    exact (bdd_linear_iff T c f).mp ⟨_, h.1⟩
  · intro h
    exact isGLB_csInf ⟨_,0,⟨le_rfl,hT⟩,rfl⟩ (bdd_linear c h)

theorem finite_of_lsc (hT : 0 ≤ T) (c : ℝ) (hf : LowerSemicontinuousOn f (Icc 0 T)) :
    IsGLB ((fun t => f t - c * t) '' Icc 0 T)
      (sInf ((fun t => f t - c * t) '' Icc 0 T)) :=
  (finite_iff hT c f).mpr (hf.bddBelow_of_isCompact isCompact_Icc)

open AppendixC.Source AppendixC.Source.Book

theorem polynomial_finite (A : Bool) (ξ c : ℝ) :
    let U := (fun t => (if A then WA t ξ else WC t ξ) - c * t) '' Icc 0 (extent A)
    IsGLB U (sInf U) := by
  have hT : 0 ≤ extent A := by cases A <;> norm_num [extent]
  exact (finite_iff hT c _).mpr (polynomial_bdd A ξ)

/-- A finite comparison function affine in ξ. Real inversion sets W(0,ξ) = ξ. -/
def exampleW (t ξ : ℝ) := ξ - t⁻¹

theorem example_zero (ξ : ℝ) : exampleW 0 ξ = ξ := by simp [exampleW]

theorem example_concave (t : ℝ) : ConcaveOn ℝ univ (exampleW t) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b _ _ hab
  simp only [smul_eq_mul,exampleW]
  linarith only [congrArg (fun c => c * t⁻¹) hab]

/-- For the constant estimator g=0 the risk at s is e(s)=s². At the
site z=0 we have ξ=e(0)=0 and τ=0. Set a=1. The pointwise comparison
holds for every displacement, in particular at each minimizing action. -/
theorem example_risk (u : ℝ) : exampleW |u| 0 ≤ u ^ 2 + u ^ 2 := by
  unfold exampleW
  exact (sub_nonpos.mpr (inv_nonneg.mpr (abs_nonneg u))).trans
    (add_nonneg (sq_nonneg u) (sq_nonneg u))

/-- At x=1/2 the minimum stage cost is 1/8 at s=1/4. -/
theorem example_minimum :
    IsLeast ((fun s : ℝ => (1/2-s)^2 + s^2) '' univ) (1/8) := by
  refine ⟨⟨1/4,mem_univ _,by norm_num⟩,?_⟩
  rintro _ ⟨s,_,rfl⟩
  linarith only [sq_nonneg (s - 1/4)]

theorem example_unbounded (ξ c : ℝ) :
    ¬ BddBelow ((fun t => exampleW t ξ - c * t) '' Icc 0 1) := by
  rw [bdd_linear_iff]
  rintro ⟨b,hb⟩
  let r := |ξ - b| + 1
  have h1 : 1 ≤ r := le_add_of_nonneg_left (abs_nonneg _)
  have hp : 0 < r := lt_of_lt_of_le one_pos h1
  have ht : r⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hp.le,inv_le_one_of_one_le₀ h1⟩
  have h : b ≤ exampleW r⁻¹ ξ := hb ⟨r⁻¹,ht,rfl⟩
  rw [exampleW,inv_inv] at h
  unfold r at h
  linarith only [h,le_abs_self (ξ-b)]

/-- With Lean's real sInf convention on unbounded sets the claimed lower
bound would be false. Here z=0, x=1/2, s=1/4, L=T=d₀=1 and H(x)=1/8. -/
theorem example_real_sInf :
    1/8 < min (1 : ℝ) ((1/2 : ℝ)^2 +
      min 1 (sInf ((fun t => exampleW t 0 - 1 * t) '' Icc 0 1))) := by
  rw [Real.sInf_of_not_bddBelow (example_unbounded 0 1)]
  norm_num

#print axioms finite_iff
#print axioms finite_of_lsc
#print axioms polynomial_finite
#print axioms example_concave
#print axioms example_risk
#print axioms example_minimum
#print axioms example_unbounded
#print axioms example_real_sInf
end WitsExt.SiteFinite
