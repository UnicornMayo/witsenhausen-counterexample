import BBase

/-! Projection of receiver estimates and splitting of risk at an intervening action. -/
noncomputable section
namespace AppendixB
open MeasureTheory Real AppendixA Set
set_option maxHeartbeats 1500000

def project (s z : ℝ) (g : ℝ → ℝ) (y : ℝ) :=
  max (min s z) (min (max s z) (g y))

variable {g : ℝ → ℝ} {s l r z t : ℝ}

theorem project_estimator (hg : Estimator g) (s z : ℝ) : Estimator (project s z g) := by
  refine ⟨measurable_const.max (measurable_const.min hg.measurable),?_⟩
  let M := max |min s z| |max s z|
  have hm : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨M,hm,fun y => ?_⟩
  have hlo : min s z ≤ project s z g y := le_max_left _ _
  have hhi : project s z g y ≤ max s z := max_le min_le_max (min_le_left _ _)
  exact (abs_le_max_abs_abs hlo hhi).trans (le_mul_of_one_le_right hm
    (le_add_of_nonneg_right (abs_nonneg y)))

/-- Projection shortens the error at every action in the segment. -/
theorem project_sq (g : ℝ → ℝ) (ht : t ∈ uIcc s z) (y : ℝ) :
    (project s z g y - t)^2 ≤ (g y - t)^2 := by
  have hl : min s z ≤ t := ht.1
  have hr : t ≤ max s z := ht.2
  rw [sq_le_sq,project]
  rcases le_total (g y) (min s z) with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h),abs_of_nonpos (sub_nonpos.mpr hl),
      abs_of_nonpos (sub_nonpos.mpr (h.trans hl))]
    linarith
  rw [max_eq_right (le_min min_le_max h)]
  rcases le_total (g y) (max s z) with k|k
  · rw [min_eq_right k]
  rw [min_eq_left k,abs_of_nonneg (sub_nonneg.mpr hr),
    abs_of_nonneg (sub_nonneg.mpr (hr.trans k))]
  linarith

theorem project_riskAt (g : ℝ → ℝ) (ht : t ∈ uIcc s z) (y : ℝ) :
    riskAt (project s z g) t y ≤ riskAt g t y :=
  mul_le_mul_of_nonneg_right (project_sq g ht _) (phi_pos y).le

theorem project_risk (hg : Estimator g) (ht : t ∈ uIcc s z) :
    risk (project s z g) t ≤ risk g t :=
  integral_mono ((project_estimator hg s z).int_risk t) (hg.int_risk t) (project_riskAt g ht)

theorem project_le (hg : Estimator g) (s z : ℝ) : risk (project s z g) s ≤ risk g s :=
  project_risk hg left_mem_uIcc

theorem project_mark_le (hg : Estimator g) (s z : ℝ) : mark (project s z g) z ≤ mark g z :=
  integral_mono ((project_estimator hg s z).int_mark z) (hg.int_mark z) fun y =>
    mul_le_mul_of_nonneg_left (project_riskAt g right_mem_uIcc y) (by unfold mask; positivity)

/-- For each observation, at most one projected error at the intervening action is nonzero. -/
theorem project_sum_point (g : ℝ → ℝ) (hl : l ≤ s) (hr : s ≤ r) (y : ℝ) :
    riskAt (project s l g) s y + riskAt (project s r g) s y ≤ riskAt g s y := by
  rcases le_total (g (s+y)) s with h|h
  · have hz : project s r g (s+y) = s := by
      rw [project,min_eq_left hr,max_eq_left ((min_le_right _ _).trans h)]
    have hu : riskAt (project s r g) s y = 0 := by simp [riskAt,err,hz]
    rw [hu,add_zero]
    exact project_riskAt g left_mem_uIcc y
  have hz : project s l g (s+y) = s := by
    rw [project,max_eq_left hl,min_eq_left h,max_eq_right (min_le_left _ _)]
  have hu : riskAt (project s l g) s y = 0 := by simp [riskAt,err,hz]
  rw [hu,zero_add]
  exact project_riskAt g left_mem_uIcc y

theorem project_sum_le (hg : Estimator g) (hl : l ≤ s) (hr : s ≤ r) :
    risk (project s l g) s + risk (project s r g) s ≤ risk g s := by
  have h1 := (project_estimator hg s l).int_risk s
  have h2 := (project_estimator hg s r).int_risk s
  unfold risk
  rw [← integral_add h1 h2]
  exact integral_mono (h1.add h2) (hg.int_risk s) (project_sum_point g hl hr)

#print axioms project_mark_le
#print axioms project_sum_le
end AppendixB
