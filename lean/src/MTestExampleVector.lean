import MTestData
import MTestExample

/-! The same failure of closedness in the test-vector formulation. -/
noncomputable section
namespace MainPaper.Gaussian
open AppendixA Set

namespace Obstruction
def tests (i : Bool) : Test :=
  if i then ⟨ρ,by unfold ρ; fun_prop,fun y => (pos y).le,le,0,0⟩
  else ⟨fun _ => 1,measurable_const,fun _ => zero_le_one,fun _ => le_rfl,0,0⟩

def vector (p : ℝ × ℝ) (i : Bool) : ℝ := if i then p.2 else p.1

lemma vector_cont : Continuous vector := by
  apply continuous_pi
  intro i
  cases i
  · exact continuous_fst
  exact continuous_snd

theorem tests_eq (g : ℝ → ℝ) :
    (fun i => (tests i).value g) =
      vector (weighted (fun _ => 1) g 0,weighted ρ g 0) := by
  funext i
  cases i <;> simp [Test.value,tests,vector]
end Obstruction

open Obstruction in
theorem nonclosure_vector :
    let A := {v : Bool → ℝ | ∃ g : ℝ → ℝ, Estimator g ∧ v = fun i => (tests i).value g}
    (fun _ => 1) ∈ closure A ∧ (fun _ => 1) ∉ A := by
  intro A
  have h : vector '' pairs ⊆ A := by
    rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨g,hg,(tests_eq g).symm⟩
  have hl := image_closure_subset_closure_image vector_cont (mem_image_of_mem _ nonclosure_example.1)
  have he : vector (1,1) = fun _ => 1 := by funext i; cases i <;> rfl
  refine ⟨he ▸ closure_mono h hl,?_⟩
  rintro ⟨g,hg,hg'⟩
  apply nonclosure_example.2
  rw [tests_eq] at hg'
  exact ⟨g,hg,Prod.ext (congrFun hg' false) (congrFun hg' true)⟩

#print axioms nonclosure_vector
end MainPaper.Gaussian
