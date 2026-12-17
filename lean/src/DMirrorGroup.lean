import DMirror
import DGroup

/-! Reflection identifies the physical interval and preserves the spread
and variance of the actions. The hypothesis on the exterior separation
is directional and belongs in the outward orientation. -/
noncomputable section
namespace AppendixD
open MeasureTheory Set AppendixA
open Bayes (group source actionVar stateVar)
set_option maxHeartbeats 1300000
variable {S g : ℝ → ℝ} {L U x m s z : ℝ}
local instance : source.IsNegInvariant := ⟨mirror_source.map_eq⟩

theorem mirror_source_Icc (L U : ℝ) : source (Icc (-U) (-L)) = source (Icc L U) := by
  have he : (fun x : ℝ => -x) ⁻¹' Icc L U = Icc (-U) (-L) := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  rw [← he]
  exact mirror_source.measure_preimage measurableSet_Icc.nullMeasurableSet

theorem mirror_group_integral (f : ℝ → ℝ) (L U : ℝ) :
    (∫ x, f x ∂group (-U) (-L)) = ∫ x, f (-x) ∂group L U := by
  unfold group ProbabilityTheory.cond
  rw [integral_smul_measure,integral_smul_measure,mirror_source_Icc,
    ← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Icc,
    ← integral_neg_eq_self ((Icc (-U) (-L)).indicator f) source]
  congr 2
  funext x
  have hx : -x ∈ Icc (-U) (-L) ↔ x ∈ Icc L U := by
    simp only [mem_Icc,neg_le_neg_iff,and_comm]
  by_cases h : x ∈ Icc L U
  · rw [indicator_of_mem (hx.mpr h),indicator_of_mem h]
  rw [indicator_of_notMem (mt hx.mp h),indicator_of_notMem h]

theorem mirror_groupMean (S : ℝ → ℝ) (L U : ℝ) :
    groupMean (reflect S) (-U) (-L) = -groupMean S L U := by
  rw [groupMean,mirror_group_integral,groupMean,←integral_neg]
  simp only [reflect,neg_neg]

theorem mirror_actionVar (S : ℝ → ℝ) (L U : ℝ) :
    actionVar (reflect S) (-U) (-L) = actionVar S L U := by
  change (∫ x, (reflect S x-groupMean (reflect S) (-U) (-L))^2 ∂group (-U) (-L)) =
    ∫ x, (S x-groupMean S L U)^2 ∂group L U
  rw [mirror_groupMean,mirror_group_integral]
  congr 1
  funext x
  simp only [reflect,neg_neg]
  ring

theorem mirror_stateVar (L U : ℝ) : stateVar (-U) (-L) = stateVar L U := by
  have h : reflect id = id := by ext x; simp [reflect]
  have h₁ := mirror_actionVar id L U
  rw [h] at h₁
  exact h₁

theorem Accurate.mirror (h : Accurate g m) : Accurate (reflect g) (-m) :=
  ⟨by rw [reflect_slope,h.stat,neg_zero],by rw [reflect_risk]; exact h.low⟩

theorem Short.mirror (h : Short g m x s) : Short (reflect g) (-m) (-x) (-s) := by
  have he (t : ℝ) : |-t- -m| = |t-m| := by rw [show -t- -m = -(t-m) by ring,abs_neg]
  refine ⟨reflect_minimum h.best,by rw [he]; exact h.near,by rw [reflect_risk]; exact h.low,
    by rw [he,he]; exact h.shift,?_⟩
  rw [reflect_risk,he,he]
  exact h.strong

theorem Arc.mirror_action (h : Arc g m L U) (hx : x ∈ Icc (-U) (-L)) :
    Short (reflect g) (-m) x (-(branch g m (-x))) := by
  have hx' : -x ∈ Icc L U := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  simpa only [neg_neg] using (h.short _ hx').mirror

theorem Arc.mirror_value (h : Arc g m L U) (hx : x ∈ Icc (-U) (-L)) :
    branch (reflect g) (-m) x = -(branch g m (-x)) :=
  (h.mirror_action hx).value (reflect_estimator h.est)

theorem Segment.mirror (h : Segment S g m L U) :
    Segment (reflect S) (reflect g) (-m) (-U) (-L) := by
  refine ⟨⟨reflect_estimator h.est,h.center.mirror,neg_lt_neg h.right,neg_lt_neg h.left,?_⟩,
    ?_,⟨by linarith only [h.radii.2],by linarith only [h.radii.1]⟩,
    by linarith only [h.length]⟩
  · intro x hx
    rw [h.mirror_value hx]
    exact h.mirror_action hx
  intro x hx
  have hx' : -x ∈ Ioo L U := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  rw [h.mirror_value (Ioo_subset_Icc_self hx),reflect,h.agrees hx']

theorem Retained.mirror_summary (h : Retained S g m L U z) :
    Segment (reflect S) (reflect g) (-m) (-U) (-L) ∧
    -z = groupMean (reflect S) (-U) (-L) ∧
    (∀ x ∈ Icc (-U) (-L), |branch (reflect g) (-m) x - -z| ≤ 0.375) ∧
    actionVar (reflect S) (-U) (-L) < 0.0107 ∧
    4.25 ≤ -L- -U ∧ -L- -U ≤ 8.76 := by
  refine ⟨h.seg.mirror,by rw [mirror_groupMean,h.mean],?_,by rw [mirror_actionVar]; exact h.variance,
    by linarith only [h.length.1],by linarith only [h.length.2]⟩
  intro x hx
  rw [h.seg.mirror_value hx,show -branch g m (-x)- -z = -(branch g m (-x)-z) by ring,abs_neg]
  exact h.spread _ ⟨by linarith only [hx.2],by linarith only [hx.1]⟩

theorem Bayes.Separated.mirror {a b k l : ℝ} (h : Bayes.Separated S L U a b k l) :
    Bayes.Separated (reflect S) (-U) (-L) (-b) (-a) l k := by
  refine ⟨?_,?_⟩
  · rcases h.1 with hl|hr
    · exact Or.inr hl.symm
    exact Or.inl hr.symm
  have hh := (ae_restrict_iff' measurableSet_Icc.compl).mp h.2
  apply (ae_restrict_iff' measurableSet_Icc.compl).mpr
  filter_upwards [mirror_source.quasiMeasurePreserving.ae hh] with x hx
  intro hmem
  have hn : -x ∈ (Icc L U)ᶜ := by
    intro h'
    exact hmem ⟨by linarith only [h'.2],by linarith only [h'.1]⟩
  unfold reflect
  rcases hx hn with ha|ha
  · exact Or.inr (by linarith only [ha])
  exact Or.inl (by linarith only [ha])

theorem Retained.mirror_isolated (h : Retained S g m L U z) :
    Bayes.Separated (reflect S) (-U) (-L) (branch (reflect g) (-m) (-U))
      (branch (reflect g) (-m) (-L)) 4.75 3.60 := by
  have h₀ := neg_le_neg (h.seg.left.trans h.seg.right).le
  rw [h.seg.mirror_value (left_mem_Icc.mpr h₀),h.seg.mirror_value (right_mem_Icc.mpr h₀),
    neg_neg,neg_neg]
  exact Bayes.Separated.mirror h.isolated

theorem Retained.mirror_ae (h : Retained S g m L U z) :
    ∀ᵐ x ∂group (-U) (-L), |reflect S x - -z| ≤ 0.375 := by
  filter_upwards [Bayes.group_interior (-U) (-L)] with x hx
  rw [h.seg.mirror.agrees hx]
  exact h.mirror_summary.2.2.1 _ (Ioo_subset_Icc_self hx)

#print axioms mirror_groupMean
#print axioms mirror_actionVar
#print axioms mirror_stateVar
#print axioms Segment.mirror
#print axioms Retained.mirror_summary
#print axioms Retained.mirror_isolated
#print axioms Retained.mirror_ae
end AppendixD
