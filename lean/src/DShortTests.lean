import DShortFloor

/-! Two comparisons for a minimizing action, either with the risk center
alone or with both the center and a second accurate action on the same side. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB MeasureTheory Set
set_option maxHeartbeats 1500000
variable {g : ℝ → ℝ} {m s x w t c l : ℝ}

theorem test_center (hp : risk g m ≤ 0.17) (hs : Minimum g x s) :
    risk g s ≤ 0.17+0.04*(s-m)*(2*(x-m)-(s-m)) := by
  have h := hs m
  unfold cost at h
  linarith only [hp,h]

theorem test_near (hg : Estimator g) (hp : risk g m ≤ 0.17)
    (hs : Minimum g x s) (ht : m ≤ s) (hx : x-m ≤ 4.4) :
    Contact.Near (s-m) (risk g s) (AppendixA.slope g s) := by
  constructor
  · linarith only [test_center hp hs,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht)]
  linarith only [hs.first hg,hx]

/-- The mixture with mean s is used only as a test. -/
theorem test_mixture (hp : risk g m ≤ 0.17) (hs : Minimum g x s)
    (ht : m ≤ s) (hw : s < w) (hr : risk g w ≤ 0.17) :
    risk g s ≤ 0.17+(s-m)*(w-s)/25 := by
  have h₀ := hs m
  have h₁ := hs w
  unfold cost at h₀ h₁
  have hsw := sub_nonneg.mpr hw.le
  have hms := sub_nonneg.mpr ht
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (ht.trans_lt hw))
  linarith only [mul_le_mul_of_nonneg_left h₀ hsw, mul_le_mul_of_nonneg_left hp hsw,
    mul_le_mul_of_nonneg_left h₁ hms,mul_le_mul_of_nonneg_left hr hms]

theorem test_far (hg : Estimator g) (hp : risk g m ≤ 0.17)
    (hs : Minimum g x s) (ht : m ≤ s) (hw : s < w) (hr : risk g w ≤ 0.17) :
    Contact.Far (s-m) (risk g s) (AppendixA.slope g s) (w-m) := by
  refine ⟨by linarith,?_,?_⟩
  · linarith only [test_mixture hp hs ht hw hr]
  have h := hs w
  unfold cost at h
  rw [sub_sub_sub_cancel_right,le_sub_comm,div_le_iff₀ (sub_pos.mpr hw)]
  linarith only [h,hr,congrArg (fun z => (w-s)*z) (hs.first hg)]

theorem test_both (hg : Estimator g) (hp : risk g m ≤ 0.17)
    (hs : Minimum g x s) (ht : m ≤ s) (hu : s-m ≤ 3.0225)
    (hx : x-m ≤ 4.4 ∨ ∃ w, 3.6 < w-m ∧ w-m ≤ 8.06 ∧ risk g w ≤ 0.17) :
    Contact.Near (s-m) (risk g s) (AppendixA.slope g s) ∨
      ∃ d, d ≤ 403/50 ∧ Contact.Far (s-m) (risk g s) (AppendixA.slope g s) d := by
  rcases hx with hx|⟨w,hw,hd,hr⟩
  · exact .inl (test_near hg hp hs ht hx)
  exact .inr ⟨w-m,by linarith,test_far hg hp hs ht (by linarith) hr⟩

theorem translated_curvature (hg : Estimator g) (m t : ℝ)
    (hl : ∀ v, c-l*risk g v ≤ curve g v) :
    Contact.Curvature (fun y => risk g (m+y)) (fun y => AppendixA.slope g (m+y))
      (fun y => curve g (m+y)) l c t := by
  refine ⟨?_,?_,fun _ _ => risk_nonneg _ _,fun y _ => by linarith only [hl (m+y)]⟩
  · intro y
    simpa only [Function.comp_def,mul_one] using
      (hg.risk_diff (m+y)).comp y ((hasDerivAt_id' y).const_add m)
  intro y
  simpa only [Function.comp_def,mul_one] using
    (hg.slope_diff (m+y)).comp y ((hasDerivAt_id' y).const_add m)

theorem translated_three (hg : Estimator g) (m t : ℝ) :
    Contact.Curvature (fun y => risk g (m+y)) (fun y => AppendixA.slope g (m+y))
      (fun y => curve g (m+y)) 3 (1031/1000) t :=
  translated_curvature hg m t (fun v => by linarith only [(hg.curvature v (hg.int_curve v)).1])

theorem short_low (hg : Estimator g) (hp : risk g m ≤ 0.17)
    (hs : Minimum g x s) (ht : m ≤ s) (hu : s-m ≤ 0.59)
    (hx : x-m ≤ 4.4 ∨ ∃ w, 3.6 < w-m ∧ w-m ≤ 8.06 ∧ risk g w ≤ 0.17) :
    risk g s < 0.30 := by
  have hc := test_both hg hp hs ht (by linarith) hx
  have he := Contact.short_contact (sub_nonneg.mpr ht) (by linarith)
    (translated_three hg m (s-m)) (by simp only [add_zero]; linarith)
    (by simpa only [add_sub_cancel] using hc)
  rw [add_sub_cancel] at he
  linarith

theorem short_sharp (hg : Estimator g) (_hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) (hs : Minimum g x s) (ht : m ≤ s) (hu : s-m ≤ 0.59)
    (hw : 3.6 < w-m) (hD : w-m ≤ 7.7) (hr : risk g w ≤ 0.17) :
    risk g s < 0.27 := by
  have hc := test_far hg hp hs ht (show s < w by linarith) hr
  have he := Contact.short_competitor (sub_nonneg.mpr ht) (by linarith)
    (translated_three hg m (s-m)) (by simp only [add_zero]; linarith)
    (show w-m ≤ 77/10 by linarith) (by simpa only [add_sub_cancel] using hc)
  rw [add_sub_cancel] at he
  linarith

#print axioms test_both
#print axioms short_low
#print axioms short_sharp
end AppendixD
