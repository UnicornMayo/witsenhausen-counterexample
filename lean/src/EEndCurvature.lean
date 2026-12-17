import EEndDebit

/-! Directional integration of a Hessian lower bound, allowing any
finite set of break points on which only continuity of the first
derivative is known. -/
noncomputable section
namespace AppendixE.End
open Set
set_option maxHeartbeats 1200000

theorem piecewise_mono {f : ℝ → ℝ} (s : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ s → ∃ d, HasDerivAt f d t ∧ 0 ≤ d) :
    f a ≤ f b := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    have hh (t) (ht : t ∈ interior (Icc a b)) := hd t (by rwa [interior_Icc] at ht) (by simp)
    have hm : MonotoneOn f (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
      · intro t ht
        obtain ⟨_,h,_⟩ := hh t ht
        exact h.differentiableAt.differentiableWithinAt
      intro t ht
      obtain ⟨_,h,h'⟩ := hh t ht
      rwa [h.deriv]
    exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | @insert p s _ ih =>
    by_cases hp : p ∈ Ioo a b
    · refine le_trans (ih hp.1.le (hc.mono (Icc_subset_Icc_right hp.2.le)) ?_)
        (ih hp.2.le (hc.mono (Icc_subset_Icc_left hp.1.le)) ?_)
      · exact fun t ht h => hd t ⟨ht.1,ht.2.trans hp.2⟩
          (by simp [h,ht.2.ne])
      · exact fun t ht h => hd t ⟨hp.1.trans ht.1,ht.2⟩
          (by simp [h,ht.1.ne'])
    apply ih hab hc
    intro t ht h
    have hne : t ≠ p := fun hh => hp (hh ▸ ht)
    exact hd _ ht (by simp [h,hne])

theorem rising_of_convex {f df : ℝ → ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (hc : ContinuousOn df (Icc 0 1)) (s : Finset ℝ)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ s → ∃ d, HasDerivAt df d t ∧ 0 ≤ d)
    (hz : df 0 = 0) : f 0 ≤ f 1 := by
  refine piecewise_mono ∅ zero_le_one (fun t ht => (h t ht).continuousAt.continuousWithinAt) ?_
  intro t ht _
  refine ⟨df t, h t ⟨ht.1.le,ht.2.le⟩, ?_⟩
  exact hz.symm.le.trans (piecewise_mono s ht.1.le
    (hc.mono (Icc_subset_Icc_right ht.2.le))
    (fun x hx => hd x ⟨hx.1,hx.2.trans ht.2⟩))

theorem tangent_difference {F dF L dL B : ℝ → ℝ} (s : Finset ℝ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (dF t) t)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt L (dL t) t)
    (hc : ContinuousOn dF (Icc 0 1))
    (hll : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt dL (B t) t)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ s → ∃ d, HasDerivAt dF d t ∧ B t ≤ d)
    (h0 : dF 0 = dL 0) : F 0 + (L 1-L 0) ≤ F 1 := by
  have h := rising_of_convex (f:=fun t => F t-L t) (df:=fun t => dF t-dL t)
    (fun t ht => (hf t ht).sub (hl t ht))
    (hc.sub (fun t ht => (hll t ht).continuousAt.continuousWithinAt)) s
    (by
      intro t ht he
      obtain ⟨d,hh,hb⟩ := hd t ht he
      exact ⟨d-B t, hh.sub (hll t ⟨ht.1.le,ht.2.le⟩), sub_nonneg.mpr hb⟩)
    (sub_eq_zero.mpr h0)
  linarith only [h]

#print axioms tangent_difference
end AppendixE.End
