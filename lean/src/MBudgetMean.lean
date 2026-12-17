import MBudgetBase

/-! The weighted posterior mean is admissible in the common L² space
and minimizes each pointwise quadratic, even at a zero denominator. -/
noncomputable section
namespace MainPaper.Budget
open MeasureTheory Finset
set_option maxHeartbeats 1400000

variable {ι : Type} [Fintype ι] {l h : ι → ℝ → ℝ} (d : Data l h)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)

include d in
theorem Data.mean_meas (w : ι → ℝ) : AEMeasurable (mean l h w) (ν l) := by
  have ha (i : ι) : AEMeasurable (fun y => w i*l i y) (ν l) :=
    ((d.int i).aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)).const_mul _
  have hb (i : ι) : AEMeasurable (fun y => w i*l i y * h i y) (ν l) :=
    (ha i).mul (d.sq i).aestronglyMeasurable.aemeasurable
  exact (Finset.aemeasurable_fun_sum univ (fun i _ => hb i)).div
    (Finset.aemeasurable_fun_sum univ (fun i _ => ha i))

include d hw

theorem Data.mean_bound (y : ℝ) : |mean l h w y| ≤ ∑ i, |h i y| := by
  have hp (i : ι) : 0 ≤ w i*l i y := mul_nonneg (hw i) (d.pos i y)
  have hm : 0 ≤ ∑ i, w i*l i y := sum_nonneg (fun i _ => hp i)
  rcases hm.eq_or_lt with hm|hm
  · rw [mean,← hm,div_zero,abs_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  rw [mean,abs_div,abs_of_pos hm,div_le_iff₀ hm,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul,abs_of_nonneg (hp i),mul_comm (w i*l i y)]
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => abs_nonneg (h j y)) (mem_univ i)) (hp i)

theorem Data.mean_sq : MemLp (mean l h w) 2 (ν l) := by
  have hsum : MemLp (fun y => ∑ i, ‖h i y‖) 2 (ν l) :=
    memLp_finsetSum univ (fun i _ => (d.sq i).norm)
  apply hsum.mono' (d.mean_meas w).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun y => ?_
  simpa only [Real.norm_eq_abs] using d.mean_bound hw y

theorem Data.mean_sum (y : ℝ) :
    (∑ i, w i*l i y * h i y) = (∑ i, w i*l i y)*mean l h w y := by
  by_cases hz : (∑ i, w i*l i y) = 0
  · rw [hz,zero_mul]
    have hzero := (sum_eq_zero_iff_of_nonneg
      (s:=univ) (fun i _ => mul_nonneg (hw i) (d.pos i y))).mp hz
    exact sum_eq_zero fun i hi => mul_eq_zero_of_left (hzero i hi) _
  rw [mean,mul_div_cancel₀ _ hz]

theorem Data.point_split (y z : ℝ) :
    (∑ i, w i * err l h i (fun _ => z) y) =
      charge l h w y + (∑ i, w i*l i y)*(z-mean l h w y)^2 := by
  let t := mean l h w y
  calc
    _ = ∑ i, (w i * err l h i (mean l h w) y + w i*l i y*(z^2-t^2) +
        w i*l i y * h i y * (2*(t-z))) := by
      apply sum_congr rfl
      intro i _
      unfold err t
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,d.mean_sum hw y]
      unfold charge t
      ring

theorem Data.point_min (y z : ℝ) :
    charge l h w y ≤ ∑ i, w i * err l h i (fun _ => z) y := by
  rw [d.point_split hw]
  exact le_add_of_nonneg_right (mul_nonneg (sum_nonneg (fun i _ =>
    mul_nonneg (hw i) (d.pos i y))) (sq_nonneg _))

#print axioms Data.mean_sq
#print axioms Data.point_min
end MainPaper.Budget
