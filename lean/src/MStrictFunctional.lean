import MStrictInverse
import Mathlib.Analysis.Normed.Operator.Extend

/-! The inverse-rank integral descends from measurable representatives to
the rank Hilbert space. The norm bound kills the kernel of the quotient
map, so representatives need not coincide on the entire interval. -/

noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set MainPaper.Carry
set_option maxHeartbeats 1400000

private def reps (m : Measure ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Measurable f ∧ MemLp f 2 m}
  zero_mem' := ⟨measurable_const, MemLp.zero⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨hf.add hg, hf'.add hg'⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    exact ⟨measurable_const.mul hf, hf'.const_smul c⟩

private def classes (m : Measure ℝ) : reps m →ₗ[ℝ] Lp ℝ 2 m where
  toFun f := (show MemLp f.val 2 m from f.property.2).toLp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem classes_dense (m : Measure ℝ) : DenseRange (classes m) := by
  apply Function.Surjective.denseRange
  exact fun g ↦ ⟨⟨g, (Lp.stronglyMeasurable g).measurable, (Lp.memLp g)⟩, Lp.toLp_coeFn g (Lp.memLp g)⟩

namespace Regular
variable {a α β : ℝ} {Q T : ℝ → ℝ} (b : Regular Q T a)
include b

theorem inverse_functional (ha : α ∈ U) (hb : β ∈ U) (hab : α < β)
    {D : ℝ → ℝ} (hc : Continuous D) :
    ∃ L : Space a Q T →L[ℝ] ℝ,
      ∀ (f : ℝ → ℝ) (hf : MemLp f 2 (rankMeasure a Q T)) (_hm : Measurable f),
        L (hf.toLp f) = ∫ s in Ioc (T α) (T β), f (r T s) * D s := by
  let m := rankMeasure a Q T
  let I := Ioc (T α) (T β)
  have hν : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr (by
    rw [show I = Ioc (T α) (T β) from rfl, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := T α) (b := T β)).exists_bound_of_continuousOn
    hc.continuousOn
  have hd : ∀ s ∈ Icc (T α) (T β), |D s| ≤ max M 0 :=
    fun s hs ↦ le_max_of_le_left (hM s hs)
  obtain ⟨_, _, hs⟩ := b.inverse_sq ha hb hab
  have hi (f : reps m) : IntegrableOn (fun s ↦ f.val (r T s) * D s) I volume := by
    have h := (hs f.val f.property.2 f.property.1).1
    refine (h.integrable (by norm_num)).mul_bdd hc.aestronglyMeasurable (c := M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hsi
    exact hM _ (Ioc_subset_Icc_self hsi)
  let B : reps m →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ s in I, f.val (r T s) * D s
      map_add' := by
        intro f g
        change (∫ s in I, (f.val (r T s) + g.val (r T s)) * D s) = _
        simp_rw [add_mul]
        exact integral_add (hi f) (hi g)
      map_smul' := by
        intro c f
        change (∫ s in I, c * f.val (r T s) * D s) = c * (∫ s in I, f.val (r T s) * D s)
        simp_rw [mul_assoc]
        exact integral_const_mul _ _ }
  obtain ⟨C,_,hC⟩ := b.inverse_bound ha hb hab
  have hbound : ∀ f, ‖B f‖ ≤ (C * max M 0) * ‖classes m f‖ := by
    intro f
    rw [Real.norm_eq_abs, mul_right_comm C]
    exact hC f.val f.property.2 f.property.1 D _ hc (le_max_right _ _) hd
  refine ⟨B.extendOfNorm (classes m), fun f hf hm ↦ ?_⟩
  exact LinearMap.extendOfNorm_eq (classes_dense m) ⟨_, hbound⟩ ⟨f, hm, hf⟩

#print axioms MainPaper.Strict.Regular.inverse_functional
end Regular
end MainPaper.Strict
