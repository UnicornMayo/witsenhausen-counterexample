import MStrictDense
import Mathlib.Analysis.Normed.Operator.Extend

/-! Extend the quadratic comparison from actual tests to the whole
rank space. The bound identifies tests agreeing almost everywhere,
including when the rank measure vanishes on an interval. -/

noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set Bornology
set_option maxHeartbeats 1200000

def testFns (O : Set ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Test O f}
  zero_mem' := ⟨contDiff_const, by rw [tsupport_zero]; exact empty_subset _⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨hf.add hg, (tsupport_add f g).trans (union_subset hf' hg')⟩
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    exact ⟨contDiff_const.mul hf, (tsupport_mul_subset_right (f := fun _ ↦ c) (g := f)).trans hf'⟩

variable {m : Measure ℝ} {O : Set ℝ}

def testMap (hb : IsBounded O)
    (hc : ∀ {K : Set ℝ}, IsCompact K → K ⊆ O → m K ≠ ⊤) :
    testFns O →ₗ[ℝ] Lp ℝ 2 m where
  toFun f := (test_mem hb hc (show Test O f.val from f.property)).toLp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem testMap_dense (ho : IsOpen O) (hb : IsBounded O)
    (hc : ∀ {K : Set ℝ}, IsCompact K → K ⊆ O → m K ≠ ⊤) (hm : ∀ᵐ x ∂m, x ∈ O) :
    DenseRange (testMap hb hc) := by
  intro g
  have hg := mem_testClosure ho hb hc g (hm.mono fun _ hx hn ↦ (hn hx).elim)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hg
  refine closure_mono ?_ hg
  rintro v ⟨f,hf,he⟩
  exact ⟨⟨f,hf⟩, Lp.ext ((test_mem hb hc hf).coeFn_toLp.trans he.symm)⟩

theorem extend_test {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (ho : IsOpen O) (hb : IsBounded O)
    (hc : ∀ {K : Set ℝ}, IsCompact K → K ⊆ O → m K ≠ ⊤) (hm : ∀ᵐ x ∂m, x ∈ O)
    (A : (ℝ → ℝ) → H) (hadd : ∀ f g, Test O f → Test O g → A (f+g) = A f + A g)
    (hsmul : ∀ (c : ℝ) f, Test O f → A (c • f) = c • A f)
    (hbound : ∀ f (hf : Test O f), ‖A f‖ ≤ ‖(test_mem hb hc hf).toLp f‖) :
    ∃ L : Lp ℝ 2 m →L[ℝ] H, (∀ g, ‖L g‖ ≤ ‖g‖) ∧
      ∀ f (hf : Test O f), L ((test_mem hb hc hf).toLp f) = A f := by
  let B : testFns O →ₗ[ℝ] H :=
    { toFun := fun f ↦ A f.val
      map_add' := fun f g ↦ hadd _ _ f.property g.property
      map_smul' := fun c f ↦ hsmul c _ f.property }
  have hD := testMap_dense ho hb hc hm
  have hB : ∀ f, ‖B f‖ ≤ 1 * ‖testMap hb hc f‖ := fun f ↦ by
    rw [one_mul]
    exact hbound _ f.property
  refine ⟨B.extendOfNorm (testMap hb hc), fun g ↦ ?_, fun f hf ↦ ?_⟩
  · simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le hD 1 hB g
  · exact LinearMap.extendOfNorm_eq hD ⟨1,hB⟩ ⟨f,hf⟩

#print axioms MainPaper.Strict.extend_test
end MainPaper.Strict
