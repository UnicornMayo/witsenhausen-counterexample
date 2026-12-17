import MStrictLocal
import MStrictFunctional
import MStrictAtom

noncomputable section
namespace MainPaper.Strict
open MeasureTheory MainPaper.Carry Set
set_option maxHeartbeats 1600000
namespace Regular
variable {a α β u : ℝ} {Q T f : ℝ → ℝ} (b : Regular Q T a)
variable {A : Transform a Q T} (hA : Realizes A)
include b hA

theorem extended_parts (ha : α ∈ U) (hb : β ∈ U) (hab : α < β)
    (hf : MemLp f 2 (rankMeasure a Q T)) (hm : Measurable f)
    (hs : ∀ᵐ u ∂rankMeasure a Q T, u ∉ Ioo α β → f u = 0) (g : Hilb (R.map T)) :
    inner ℝ g (A (hf.toLp f)) =
      -∫ s in Ioc (T α) (T β), f (r T s) * inner ℝ g (kernel' (law_ne b.signal) s) := by
  let D := fun s => inner ℝ g (kernel' (law_ne b.signal) s)
  have hc : Continuous D := continuous_const.inner (kernel'_continuous _)
  obtain ⟨L,hL⟩ := b.inverse_functional ha hb hab hc
  have hsub : Ioo α β ⊆ U := Ioo_subset_Ioo ha.1.le hb.2.le
  have hv := mem_testClosure isOpen_Ioo (bounded_U.subset hsub)
    (m := rankMeasure a Q T) (fun h k => b.finite h (k.trans hsub)) (hf.toLp f) (by
      filter_upwards [hs,hf.coeFn_toLp] with u hu he
      rwa [he])
  rw [← SetLike.mem_coe,Submodule.topologicalClosure_coe] at hv
  have hclosed : IsClosed {v : Space a Q T | inner ℝ g (A v) = -L v} :=
    isClosed_eq (continuous_const.inner A.continuous) L.continuous.neg
  have hsub' : (testSpace (rankMeasure a Q T) (Ioo α β) : Set (Space a Q T)) ⊆
      {v | inner ℝ g (A v) = -L v} := by
    rintro v ⟨j,hj,he⟩
    change inner ℝ g (A v) = -L v
    have hm' := b.mem (hj.mono hsub)
    have he' : v = hm'.toLp j := Lp.ext (he.trans hm'.coeFn_toLp.symm)
    rw [b.pair_parts hA ha hb hab hj he,he',hL j hm' hj.1.continuous.measurable]
  exact (show inner ℝ g (A (hf.toLp f)) = -L (hf.toLp f) from
    closure_minimal hsub' hclosed hv).trans (congrArg Neg.neg (hL f hf hm))

theorem on_spike (hu : u ∈ U) :
    A ((b.spike_mem hu).toLp (spike u)) =
      kernel (law_ne b.signal) (Function.leftLim T u) - kernel (law_ne b.signal) (T u) := by
  obtain ⟨α,β,ha,hb,hab,hs⟩ := surround isCompact_singleton (singleton_subset_iff.mpr hu)
  have h : u ∈ Ioo α β := hs (mem_singleton _)
  have hm : Measurable (spike u) := measurable_const.indicator (measurableSet_singleton u)
  have hz : ∀ᵐ x ∂rankMeasure a Q T, x ∉ Ioo α β → spike u x = 0 := by
    filter_upwards with x hx
    exact indicator_of_notMem (fun h' => hx (hs h')) _
  apply ext_inner_left ℝ
  intro g
  rw [b.extended_parts hA ha hb hab (b.spike_mem hu) hm hz g]
  exact b.spike_eval ha hb h g

end Regular
#print axioms Regular.extended_parts
#print axioms Regular.on_spike
end MainPaper.Strict
