import MTestSeparate
import MTestMix
import MTestExampleVector

/-! Theorem 4.1. Gaussian risks and their derivatives.
A test fixes its weight, action and nonnegative derivative order.
The admissible class is precisely the measurable estimators of at most
linear growth. The extended infimum includes all singular cases. -/
noncomputable section
namespace MainPaper.Gaussian
open MeasureTheory AppendixA
open scoped ENNReal
set_option maxHeartbeats 1600000

variable {ι : Type*} [Fintype ι] (T : ι → Test)

omit [Fintype ι] in
theorem attainable_eq : attainable T =
    {v : ι → ℝ | ∃ g : ℝ → ℝ, Estimator g ∧
      v = fun i => ∫ y, (T i).point y (g y)} := by
  ext v
  refine exists_congr fun g => and_congr_right fun hg => ?_
  simp_rw [Test.value_eq _ hg]

theorem convex_tests : Convex ℝ (closure (attainable T)) := by
  rw [attainable_eq]
  exact convex_moments (fun i => (T i).point) (fun _ hg i => (T i).point_int hg)

theorem mem_iff (v : ι → ℝ) :
    v ∈ closure (attainable T) ↔
      ∀ α : ι → ℝ, lower T α ≤ (↑(∑ i, α i*v i) : EReal) := by
  refine ⟨closed_lower T,?_⟩
  intro h
  by_contra hh
  obtain ⟨α,hα⟩ := separating_coefficients T (convex_tests T) hh
  exact hα.not_ge (h α)

theorem infimum_nonnegative (α : ι → ℝ) (h : ∀ᵐ y ∂volume, 0 ≤ C₂ T α y) :
    sInf (prices T α) = (base T α : EReal) -
      ↑(∫⁻ y, quotient (C₂ T α y) (C₁ T α y)*ENNReal.ofReal (phi y)) := by
  rw [infimum,lower,ite_eq_left h]
  rfl

theorem infimum_negative (α : ι → ℝ) (h : ¬ ∀ᵐ y ∂volume, 0 ≤ C₂ T α y) :
    sInf (prices T α) = ⊥ := by
  rw [infimum,lower,ite_eq_right h]

/-- All three claims, with the quadratic expansion and its integrability. -/
theorem gaussian_tests :
    Convex ℝ (closure (attainable T)) ∧
    (∀ α : ι → ℝ, (∀ g : ℝ → ℝ, Estimator g →
        Integrable (fun y => (C₂ T α y * g y ^ 2 - 2*C₁ T α y*g y)*phi y) ∧
        objective T α g = base T α + ∫ y, (C₂ T α y * g y ^ 2 - 2*C₁ T α y*g y)*phi y) ∧
      sInf (prices T α) = lower T α) ∧
    ∀ v : ι → ℝ, v ∈ closure (attainable T) ↔
      ∀ α : ι → ℝ, lower T α ≤ (↑(∑ i, α i*v i) : EReal) :=
  ⟨convex_tests T,fun α => ⟨fun _ hg => expansion T α hg,infimum T α⟩,mem_iff T⟩

theorem closure_needed :
    (fun _ => (1:ℝ)) ∈ closure (attainable Obstruction.tests) ∧
    (fun _ => (1:ℝ)) ∉ attainable Obstruction.tests := nonclosure_vector

#print axioms gaussian_tests
#print axioms majorant_bound
#print axioms closure_needed
end MainPaper.Gaussian
