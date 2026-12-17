import MTestMixSplit
import ARisk
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Convex.Topology

/-! Theorem 4.1, convexity of the closure. Mix the two estimators on
one measurable set chosen for the entire vector of integrands. The
two linear growth constants combine to give one growth bound. -/
noncomputable section
namespace MainPaper.Gaussian
open MeasureTheory Set AppendixA
set_option maxHeartbeats 1200000

lemma estimator_piecewise {T : Set ℝ} [DecidablePred (· ∈ T)] (ht : MeasurableSet T)
    {g h : ℝ → ℝ} (hg : Estimator g) (hh : Estimator h) :
    Estimator (T.piecewise g h) := by
  obtain ⟨K,hK,hg'⟩ := hg.growth
  obtain ⟨L,hL,hh'⟩ := hh.growth
  refine ⟨hg.measurable.piecewise ht hh.measurable,K+L,add_nonneg hK hL,fun x => ?_⟩
  by_cases hx : x ∈ T
  · rw [piecewise_eq_of_mem _ _ _ hx]
    exact (hg' _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) (by positivity))
  rw [piecewise_eq_of_notMem _ _ _ hx]
  exact (hh' _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) (by positivity))

variable {ι : Type*} [Fintype ι]
variable (F : ι → ℝ → ℝ → ℝ)

def vectorIntegrand (g : ℝ → ℝ) (x : ℝ) := fun i => F i x (g x)

variable (hi : ∀ g : ℝ → ℝ, Estimator g → ∀ i, Integrable (fun x => F i x (g x)))

include hi in
lemma vector_integral {g : ℝ → ℝ} (hg : Estimator g) :
    (∫ x, vectorIntegrand F g x) = fun i => ∫ y, F i y (g y) := by
  exact funext (eval_integral (f := vectorIntegrand F g) (hi g hg))

include hi in
lemma mixed_integral {g h : ℝ → ℝ} (hg : Estimator g) (hh : Estimator h)
    {T : Set ℝ} [DecidablePred (· ∈ T)] (ht : MeasurableSet T) :
    (∫ x, vectorIntegrand F (T.piecewise g h) x) =
    (∫ x in T, vectorIntegrand F g x - vectorIntegrand F h x) +
    (∫ x, vectorIntegrand F h x) := by
  have he : vectorIntegrand F (T.piecewise g h) =
      T.piecewise (vectorIntegrand F g) (vectorIntegrand F h) := by
    ext x i
    by_cases hx : x ∈ T <;> simp [vectorIntegrand,hx]
  have hg' : Integrable (vectorIntegrand F g) := Integrable.of_eval (hi g hg)
  have hh' : Integrable (vectorIntegrand F h) := Integrable.of_eval (hi h hh)
  rw [he,integral_piecewise ht hg'.integrableOn hh'.integrableOn,
    integral_sub hg'.restrict hh'.restrict,← integral_add_compl ht hh',← add_assoc,
    sub_add_cancel]

include hi in
theorem convex_moments :
    Convex ℝ (closure {v : ι → ℝ | ∃ g : ℝ → ℝ, Estimator g ∧
      v = fun i => ∫ y, F i y (g y)}) := by
  classical
  intro u hu v hv a b ha hb hab
  let L : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) := fun x y => a • x + b • y
  have hL : Continuous (Function.uncurry L) :=
    by unfold L Function.uncurry; fun_prop
  rw [← closure_closure]
  refine map_mem_closure₂ (f := L) hL hu hv ?_
  rintro x ⟨g,hg,rfl⟩ y ⟨h,hh,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hg' : Integrable (vectorIntegrand F g) := Integrable.of_eval (hi g hg)
  have hh' : Integrable (vectorIntegrand F h) := Integrable.of_eval (hi h hh)
  obtain ⟨T,ht,hT⟩ := split_integral ha (show a ≤ 1 by linarith only [hb,hab])
    (hg'.sub hh') hε
  refine ⟨_,⟨T.piecewise g h,estimator_piecewise ht hg hh,rfl⟩,?_⟩
  have identity (x y : ι → ℝ) : L x y = a • (x-y) + y := by
    have hy : a • y + b • y = y := by rw [← add_smul,hab,one_smul]
    unfold L
    rw [smul_sub,sub_add_eq_add_sub,add_sub_assoc]
    have hz : y - a • y = b • y := sub_eq_iff_eq_add.mpr ((add_comm _ _).trans hy).symm
    rw [hz]
  rw [← vector_integral F hi hg,← vector_integral F hi hh,
    ← vector_integral F hi (estimator_piecewise ht hg hh),
    mixed_integral F hi hg hh ht, identity, dist_add_right,
    ← integral_sub hg' hh']
  exact hT

end MainPaper.Gaussian
