import TiltTerms
import XJoint
import Mathlib.Analysis.Convex.Continuous

/-! The Appendix A price, in the same primitive terms used by Appendix C.
Removing the common quadratic yields a jointly concave function of the
comparison site, mark and state on each affine piece of the inward shift. -/
noncomputable section
namespace AppendixA
open Set AppendixC.Source AppendixC.Source.Book
set_option maxHeartbeats 1200000

def price (A : Bool) (z ξ x : ℝ) : ℝ :=
  min (siteCap z x)
    (sInf ((fun t => localTerm A z ξ t x) '' Icc 0 (extent A)))

theorem price_le_iff {A : Bool} {z ξ x H : ℝ} :
    price A z ξ x ≤ H ↔
    siteCap z x ≤ H ∨ ∃ t, 0 ≤ t ∧ t ≤ extent A ∧ localTerm A z ξ t x ≤ H := by
  have hc : IsCompact ((fun t => localTerm A z ξ t x) '' Icc 0 (extent A)) := by
    apply isCompact_Icc.image
    cases A <;> simp only [localTerm, Bool.false_eq_true, ↓reduceIte, WA, WC] <;> fun_prop
  have h0 : 0 ≤ extent A := by cases A <;> norm_num [extent]
  rw [price,min_le_iff]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := hc.sInf_mem ⟨_,0,⟨le_rfl,h0⟩,rfl⟩
    exact ⟨t,ht.1,ht.2,he.le.trans h⟩
  · rintro ⟨t,ht,ht',hp⟩
    exact le_trans (csInf_le hc.bddBelow ⟨t,⟨ht,ht'⟩,rfl⟩) hp

theorem price_cap (A : Bool) (z ξ x : ℝ) : price A z ξ x ≤ siteCap z x :=
  price_le_iff.mpr (Or.inl le_rfl)

theorem price_trial (A : Bool) (z ξ x : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ extent A) :
    price A z ξ x ≤ localTerm A z ξ t x :=
  price_le_iff.mpr (Or.inr ⟨t,ht,ht',le_rfl⟩)

end AppendixA

namespace WitsExt.SiteFinite
open Set AppendixC.Source AppendixC.Source.Book

/-- The actual Type 1 and Type 2 comparison functions from S3.1. -/
theorem polynomial_bdd (A : Bool) (ξ : ℝ) :
    BddBelow ((fun t => if A then WA t ξ else WC t ξ) '' Icc 0 (extent A)) := by
  apply IsCompact.bddBelow
  apply isCompact_Icc.image
  cases A <;> simp only [Bool.false_eq_true, ↓reduceIte, WA, WC] <;> fun_prop

end WitsExt.SiteFinite

namespace WitsExt.Site
open Set AppendixA AppendixC.Source AppendixC.Source.Book
set_option maxHeartbeats 2200000

def benchmark (A : Bool) : Data where
  a := 1/25
  positive := by norm_num
  T := extent A
  extent := by cases A <;> norm_num [extent]
  L := 0.31
  τ z := if A then tilt z else 0
  W t ξ := if A then WA t ξ else WC t ξ

theorem benchmark_finite (A : Bool) (ξ : ℝ) : (benchmark A).FiniteAt ξ :=
  SiteFinite.polynomial_bdd A ξ

theorem price_eq (A : Bool) (z ξ x : ℝ) : (benchmark A).price z ξ x = price A z ξ x := by
  have hp := Data.self_below (z:=z) (x:=x) (benchmark_finite A ξ)
  apply le_antisymm
  · rcases (price_le_iff (A:=A) (z:=z) (ξ:=ξ) (x:=x)).mp le_rfl with h|⟨t,ht,ht',h⟩
    · have hu := hp.1
      change (benchmark A).price z ξ x - (1/25)*(x-z)^2 ≤ 0.31 at hu
      unfold siteCap at h
      linarith only [hu,h]
    · have hu := hp.2 t ⟨ht,ht'⟩
      change (benchmark A).price z ξ x - (1/25)*(x-z)^2 ≤
        (if A then WA t ξ else WC t ξ) - 2*(1/25)*|x-z+(if A then tilt z else 0)| *t at hu
      unfold localTerm at h
      linarith only [hu,h]
  · apply (Data.below_iff (benchmark_finite A ξ)).mp
    constructor
    · change price A z ξ x - (1/25)*(x-z)^2 ≤ 0.31
      have hh := price_cap A z ξ x
      unfold siteCap at hh
      linarith only [hh]
    · intro t ht
      have hh := price_trial A z ξ x ht.1 ht.2
      change price A z ξ x - (1/25)*(x-z)^2 ≤
        (if A then WA t ξ else WC t ξ) - 2*(1/25)*|x-z+(if A then tilt z else 0)| *t
      unfold localTerm at hh
      linarith only [hh]

theorem benchmark_joint (A : Bool) : (benchmark A).Joint univ (price A) := by
  have eq : price A = (benchmark A).price := funext fun z => funext fun ξ =>
    funext fun x => (price_eq A z ξ x).symm
  rw [eq]
  refine Data.price_joint convex_univ (fun ξ _ => benchmark_finite A ξ) ?_
  intro t _
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v _ _ hs
  rw [show v=1-u by linarith]
  apply le_of_eq
  cases A <;> simp [benchmark,WA,WC] <;> ring

theorem price_joint (A : Bool) (z ξ x w η y : ℝ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u+v=1)
    (ha : tilt (u*z+v*w)=u*tilt z+v*tilt w) :
    u*(price A z ξ x-(x-z)^2/25)+v*(price A w η y-(y-w)^2/25) ≤
    price A (u*z+v*w) (u*ξ+v*η) (u*x+v*y) - (u*x+v*y-(u*z+v*w))^2/25 := by
  have he : (benchmark A).τ (u*z+v*w)=u*(benchmark A).τ z+v*(benchmark A).τ w := by
    cases A <;> simp [benchmark,ha]
  have h := benchmark_joint A z ξ x w η y (mem_univ _) (mem_univ _) u v hu hv huv he
  simp only [benchmark] at h
  linarith only [h]

end WitsExt.Site

namespace AppendixA
open Set AppendixC.Source AppendixC.Source.Book

theorem price_joint (A : Bool) (z ξ x w η y : ℝ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u+v=1)
    (ha : tilt (u*z+v*w)=u*tilt z+v*tilt w) :
    u*(price A z ξ x-(x-z)^2/25)+v*(price A w η y-(y-w)^2/25) ≤
    price A (u*z+v*w) (u*ξ+v*η) (u*x+v*y) - (u*x+v*y-(u*z+v*w))^2/25 :=
  WitsExt.Site.price_joint A z ξ x w η y hu hv huv ha

theorem price_concave_mark (A : Bool) (z x : ℝ) :
    ConcaveOn ℝ univ (fun ξ => price A z ξ x) := by
  refine ⟨convex_univ,?_⟩
  intro ξ _ η _ u v hu hv huv
  simp only [smul_eq_mul]
  have c (x : ℝ) : u*x+v*x=x := by rw [← add_mul,huv,one_mul]
  have h := price_joint A z ξ x z η x hu hv huv (by rw [c,c])
  rw [c z,c x] at h
  linarith only [h, c ((x-z)^2/25)]

theorem price_concave_state (A : Bool) (z ξ : ℝ) :
    ConcaveOn ℝ univ (fun x => price A z ξ x-x^2/25) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul]
  have c (x : ℝ) : u*x+v*x=x := by rw [← add_mul,huv,one_mul]
  have h := price_joint A z ξ x z ξ y hu hv huv (by rw [c,c])
  rw [c z,c ξ] at h
  linarith only [h,c (z^2)]

theorem price_concave_site (A : Bool) (ξ x : ℝ) {S : Set ℝ} (hc : Convex ℝ S)
    (ha : ∃ s : ℝ, ∀ z w : ℝ, z ∈ S → w ∈ S → tilt w = tilt z + s*(w-z)) :
    ConcaveOn ℝ S (fun z => price A z ξ x-z^2/25) := by
  refine ⟨hc,?_⟩
  intro z hz w hw u v hu hv huv
  simp only [smul_eq_mul]
  have hmem : u*z+v*w ∈ S := hc hz hw hu hv huv
  obtain ⟨s,hs⟩ := ha
  have hτ : tilt (u*z+v*w)=u*tilt z+v*tilt w := by
    rw [hs _ _ hz hmem,hs _ _ hz hw,show v=1-u by linarith]
    ring
  have c (x : ℝ) : u*x+v*x=x := by rw [← add_mul,huv,one_mul]
  have h := price_joint A z ξ x w ξ x hu hv huv hτ
  rw [c x,c ξ] at h
  linarith only [h,c (x^2)]

theorem price_concave_cell (A : Bool) (ξ x : ℝ) (i : ℤ) :
    ConcaveOn ℝ (Icc ((i:ℝ)/20) (((i:ℝ)+1)/20)) (fun z => price A z ξ x-z^2/25) :=
  price_concave_site A ξ x (convex_Icc _ _) (tilt_affine i)

#print axioms price_le_iff
#print axioms price_joint
#print axioms price_concave_mark
#print axioms price_concave_state
#print axioms price_concave_site
end AppendixA
