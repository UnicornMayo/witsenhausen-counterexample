import EReference

/-! Corollary E.12. The functional equation determines its solution on
the whole real line, without any regularity requirement on a candidate. -/
noncomputable section
namespace AppendixE.Ref
set_option maxHeartbeats 2100000

def MidpointLaw (d : ℝ → ℝ) : Prop :=
  ∀ z, d ((z+next z)/2) = next z - z

theorem law : MidpointLaw ref := fun z => (defining z).2

theorem law_unique {d : ℝ → ℝ} (h : MidpointLaw d) : d = ref :=
  by
    rw [← WitsExt.benchmark_ref]
    apply WitsExt.benchmark.law_unique
    unfold WitsExt.Radius.MidpointLaw
    rwa [WitsExt.benchmark_succ]

theorem spacing_law : (∃! d : ℝ → ℝ, MidpointLaw d) ∧
    (∀ m, ref (-m) = ref m) ∧ StrictConvexOn ℝ Set.univ ref ∧
    (∀ x y, |ref x-ref y| ≤ 10/106*|x-y|) :=
  ⟨⟨ref,law,fun _ h => law_unique h⟩,ref_even,ref_strict,ref_lip⟩

#print axioms law_unique
#print axioms spacing_law
end AppendixE.Ref
