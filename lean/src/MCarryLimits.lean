import MCarryQuantile
import MCarryShift
import Mathlib.Topology.Order.LeftRightLim

/-! Rank transport preserves the two limiting actions at each switch. -/
noncomputable section
namespace MainPaper.Carry
open MeasureTheory MainPaper.Scalar Set Function Filter Topology

private theorem tendsto_left {f : ℝ → ℝ} (hc : Continuous f) (hm : StrictMono f) (x : ℝ) :
    Tendsto f (𝓝[<] x) (𝓝[<] (f x)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hc.continuousWithinAt.tendsto
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  exact hm hy

/-- A change of rank preserves the left limit, even for the fallback
convention in Function.leftLim where no limit exists. -/
theorem Shift.left_lim (D : Shift) (T : ℝ → ℝ) (u : ℝ) :
    leftLim (T ∘ D.v.symm) (D.v u) = leftLim T u := by
  by_cases h : ∃ y, Tendsto T (𝓝[<] u) (𝓝 y)
  · have hd := tendsto_left D.v.symm.continuous D.v.symm.strictMono (D.v u)
    rw [D.v.symm_apply_apply] at hd
    exact leftLim_eq_of_tendsto ((tendsto_leftLim_of_tendsto h).comp hd)
  have hn : ¬ ∃ y, Tendsto (T ∘ D.v.symm) (𝓝[<] (D.v u)) (𝓝 y) := by
    rintro ⟨y,hy⟩
    apply h
    refine ⟨y,?_⟩
    have he : (T ∘ D.v.symm) ∘ D.v = T := funext fun x => by simp
    simpa only [he] using hy.comp (tendsto_left D.v.continuous D.v.strictMono u)
  rw [leftLim_eq_of_not_tendsto _ hn, leftLim_eq_of_not_tendsto _ h]
  simp

namespace Quantile
variable {G : Measure ℝ} (q : Quantile G) {S : ℝ → ℝ} {u : ℝ}

theorem tendsto_lt (hu : u ∈ U) : Tendsto q.Q (𝓝[<] u) (𝓝[<] (q.Q u)) := by
  have hU : U ∈ 𝓝 u := Ioo_mem_nhds hu.1 hu.2
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (q.cont.continuousAt hU).continuousWithinAt.tendsto
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with v hv hvU
  exact q.strict hvU hu hv

theorem left_lim (hm : Monotone S) (hu : u ∈ U) :
    leftLim (S ∘ q.Q) u = leftLim S (q.Q u) :=
  leftLim_eq_of_tendsto ((hm.tendsto_leftLim _).comp (q.tendsto_lt hu))

theorem right_cont (hr : ∀ x, ContinuousWithinAt S (Ici x) x) :
    ∀ u ∈ U, ContinuousWithinAt (S ∘ q.Q) (Ici u) u := by
  intro u hu
  have hU : U ∈ 𝓝 u := Ioo_mem_nhds hu.1 hu.2
  apply (hr (q.Q u)).tendsto.comp
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (q.cont.continuousAt hU).continuousWithinAt.tendsto
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with v hv hvU
  exact q.strict.monotoneOn hu hvU hv

/-- A right-continuous sender carries its switch at Q(u) to Q(v(u)).
The limiting actions, hence the jump size, are unchanged. -/
theorem switch_motion (D : Shift) (hm : Monotone S)
    (hr : ∀ x, ContinuousWithinAt S (Ici x) x) (hu : u ∈ U) :
    let S' := ((S ∘ q.Q) ∘ D.v.symm) ∘ rank G
    S' (q.Q (D.v u)) = S (q.Q u) ∧
    leftLim S' (q.Q (D.v u)) = leftLim S (q.Q u) ∧
    rightLim S' (q.Q (D.v u)) = rightLim S (q.Q u) ∧
    rank G (q.Q (D.v u)) - rank G (q.Q u) = D.v u - u := by
  intro S'
  let F := (q.Q ∘ D.v.symm) ∘ rank G
  have hmem (x : ℝ) : D.v.symm (rank G x) ∈ U := (D.inv_mem_iff _).mpr (q.mem x)
  have hF : StrictMono F := fun x y h => q.strict (hmem x) (hmem y)
    (D.v.symm.strictMono (q.rank_strict h))
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ht : U ∈ 𝓝 (D.v.symm (rank G x)) := Ioo_mem_nhds (hmem x).1 (hmem x).2
    exact ((q.cont.continuousAt ht).comp D.v.symm.continuous.continuousAt).comp q.rank_cont.continuousAt
  have hv := (D.mem_iff _).mpr hu
  have he : F (q.Q (D.v u)) = q.Q u := by
    simp only [F,comp_apply,q.right _ hv,D.v.symm_apply_apply]
  refine ⟨congrArg S he, ?_, ?_, by rw [q.right _ hv,q.right _ hu]⟩
  · exact (leftLim_eq_of_tendsto ((hm.tendsto_leftLim _).comp
      (tendsto_left hc hF (q.Q (D.v u))))).trans (congrArg (leftLim S) he)
  · have hs : ContinuousWithinAt S' (Ici (q.Q (D.v u))) (q.Q (D.v u)) :=
      (hr _).comp (f := F) hc.continuousWithinAt (fun _ h => hF.monotone h)
    rw [hs.rightLim_eq,(hr _).rightLim_eq]
    exact congrArg S he

#print axioms left_lim
#print axioms right_cont
#print axioms Shift.left_lim
#print axioms switch_motion
end Quantile
end MainPaper.Carry
