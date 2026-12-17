import XSite
import XFinite

/-! Finiteness of the local hypograph and the exact failure mode of using
the real infimum without this condition. -/
noncomputable section
namespace WitsExt.Site.Data
open Set WitsExt.SiteFinite

theorem finiteAt_iff_below (d : WitsExt.Site.Data) (ξ z x : ℝ) :
    d.FiniteAt ξ ↔ ∃ p : ℝ, d.Below z ξ x p := by
  refine ⟨fun hf => ⟨_,self_below hf⟩, ?_⟩
  rintro ⟨p,hp⟩
  apply (bdd_linear_iff d.T (2*d.a*|x-z+d.τ z|) (fun t => d.W t ξ)).mp
  refine ⟨p - d.a*(x-z)^2,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hp.2 t ht

theorem finiteAt_of_lsc {d : WitsExt.Site.Data} {ξ : ℝ}
    (hf : LowerSemicontinuousOn (fun t => d.W t ξ) (Icc 0 d.T)) : d.FiniteAt ξ :=
  hf.bddBelow_of_isCompact isCompact_Icc

def singularExample : WitsExt.Site.Data := ⟨1, one_pos, 1, zero_le_one, 1, fun _ => 0, exampleW⟩

theorem singular_empty (z ξ x : ℝ) : ¬ ∃ p, singularExample.Below z ξ x p := by
  rw [← finiteAt_iff_below]
  exact fun h => example_unbounded ξ 0 (bdd_linear 0 h)

/-- All the scalar hypotheses of local_cost except FiniteAt can hold
simultaneously with violation of its real-valued conclusion. -/
theorem singular_counterexample :
    let d := singularExample
    let s : ℝ := 1/4
    let x : ℝ := 1/2
    let e := fun u : ℝ => u ^ 2
    let H : ℝ := 1/8
    (∀ t, ConcaveOn ℝ univ (d.W t)) ∧
    (0 = -2*d.a*d.τ 0) ∧
    H = d.a*(x-s)^2 + e s ∧
    (∀ y : ℝ, H ≤ d.a*(x-y)^2 + e y) ∧
    |s-0| ≤ 1 ∧
    (∀ u : ℝ, |u| ≤ 1 → |u| ≤ d.T ∧
      d.W |u| 0 ≤ e (0+u) - u*0 + d.a*u^2) ∧
    H < min 1 (d.price 0 0 x) := by
  dsimp only
  refine ⟨example_concave,by norm_num [singularExample],
    by norm_num [singularExample],?_,by norm_num,?_,?_⟩
  · intro y
    simpa only [singularExample, one_mul] using
      (example_minimum.2 (mem_image_of_mem (fun s : ℝ => (1/2-s)^2 + s^2) (mem_univ y)))
  · intro u hu
    exact ⟨hu, by simpa [singularExample] using example_risk u⟩
  · have he : singularExample.trial 0 0 (1/2) = (fun t => exampleW t 0 - 1 * t) := by
      funext t
      norm_num [trial,singularExample]
    rw [price,he]
    simpa [singularExample] using example_real_sInf

#print axioms finiteAt_iff_below
#print axioms finiteAt_of_lsc
#print axioms singular_empty
#print axioms singular_counterexample
end WitsExt.Site.Data
