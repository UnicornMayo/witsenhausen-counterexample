import ALog
import Mathlib.MeasureTheory.Group.Integral
import APair
import ACorrection

noncomputable section
namespace AppendixA
open MeasureTheory Real Set Center
set_option maxHeartbeats 2000000

theorem positive_denom {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (y : ℝ) :
    0 < denom mask (coeff t) t y := by
  rcases le_or_gt (y^2) 4 with he|he
  · exact (basic ht hu he).1
  rcases le_total 0 y with hp|hp
  · exact (paired_outer ht hu (y:=y) (by nlinarith)).1
  simpa only [neg_neg] using (paired_outer ht hu (y:=-y) (by nlinarith)).2.1

def paid (t y : ℝ) := excess t y * phi y

theorem paid_nonneg {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (y : ℝ) :
    0 ≤ paid t y := by
  have h := coeff_pos t ht hu
  have h' : 0 ≤ mask y := by unfold mask; positivity
  exact mul_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg _)
    (positive_denom ht hu y) (sub_le_self _ (mul_nonneg h.le h'))))
    (by unfold phi; positivity)

def major (t y : ℝ) := 1.062*coeff t*mass t y+adjust t*correction y

theorem paid_upper {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46) (y : ℝ) :
    (paid t y + paid t (-y))/2 ≤ major t y := by
  have hφ : phi (-y) = phi y := by simp [phi]
  unfold paid major
  rw [hφ,← add_mul,← div_mul_eq_mul_div]
  rcases le_or_gt (y^2) 4 with he|he
  · exact corr_bound ht hu he
  have h : (excess t y + excess t (-y))/2 ≤ 1.062*coeff t*y^2/M t y := by
    rcases le_total 0 y with hp|hp
    · exact (paired_outer ht hu (y:=y) (by nlinarith)).2.2
    · have hh := (paired_outer ht hu (y:=-y) (by nlinarith)).2.2
      rw [neg_neg,add_comm (excess t (-y)),neg_sq,show M t (-y) = M t y by simp [M]] at hh
      exact hh
  have hn : y ∉ Icc (-2:ℝ) 2 := by
    intro hy
    nlinarith [hy.1,hy.2]
  rw [correction,Set.indicator_of_notMem hn,mul_zero,add_zero]
  refine (mul_le_mul_of_nonneg_right h (show 0 ≤ phi y by unfold phi; positivity)).trans ?_
  unfold mass
  exact le_of_eq (by ring)

theorem loss_control {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.46)
    (hi : Integrable (mass t) volume)
    (hf : Integrable (fun y : ℝ => (U t y)^2 / baseD t y * phi y) volume) :
    Integrable (fun y => (U t y)^2 / denom mask (coeff t) t y * phi y) volume ∧
    loss mask (coeff t) t ≤ free t + 1.062*coeff t*(∫ y : ℝ, mass t y) := by
  have hm : Integrable (major t) volume :=
    (hi.const_mul _).add (corr_integral.1.const_mul _)
  have hp : Integrable (paid t) volume := by
    apply (hm.const_mul 2).mono_nonneg
    · unfold paid excess U denom baseD mask phi
      fun_prop
    · exact Filter.Eventually.of_forall (paid_nonneg ht hu)
    · refine Filter.Eventually.of_forall fun y => ?_
      linarith only [paid_upper ht hu y, paid_nonneg ht hu (-y)]
  have hale : Integrable (fun y => (paid t y + paid t (-y))/2) volume :=
    (hp.add hp.comp_neg).div_const _
  have hm' : (∫ y : ℝ, major t y) = 1.062*coeff t*(∫ y : ℝ, mass t y) := by
    unfold major
    rw [integral_add (hi.const_mul _) (corr_integral.1.const_mul _),
      integral_const_mul,integral_const_mul,corr_integral.2,mul_zero,add_zero]
  have hle := integral_mono hale hm (paid_upper ht hu)
  rw [integral_div,integral_add hp hp.comp_neg,integral_neg_eq_self,hm'] at hle
  have he : (fun y => (U t y)^2 / denom mask (coeff t) t y * phi y) =
      (fun y => (U t y)^2 / baseD t y * phi y + paid t y) := by
    funext y
    unfold paid excess
    ring
  unfold loss free
  rw [he,integral_add hf hp]
  exact ⟨hf.add hp,add_le_add le_rfl (by linarith only [hle])⟩

#print axioms loss_control
end AppendixA
