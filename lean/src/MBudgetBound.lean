import MBudgetSpace
import MBudgetConvex
noncomputable section
namespace MainPaper.Budget
open MeasureTheory Finset
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] {l h : ι → ℝ → ℝ}

def loss (l h : ι → ℝ → ℝ) (i : ι) (g : Space l) := risk l h i g
namespace Data
variable (d : Data l h)
include d

theorem bounded (x : ι → ℝ) :
    Bornology.IsBounded {g : Space l | ∀ i, loss l h i g ≤ x i} := by
  let C (i : ι) := ∫ y, l i y * (h i y)^2
  rw [Metric.isBounded_iff_subset_closedBall (0 : Space l)]
  refine ⟨(∑ i, (2 * x i + 2 * C i)) + 1, ?_⟩
  intro g hg
  rw [Metric.mem_closedBall, dist_zero_right]
  have hs : ‖g‖^2 ≤ ∑ i, (2 * x i + 2 * C i) := by
    rw [d.norm_eq]
    refine sum_le_sum fun i _ => ?_
    have hi : risk l h i g ≤ x i := hg i
    apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)) (2*C i))
    unfold risk C
    rw [←integral_const_mul, ←integral_const_mul,
      ←integral_add ((d.int_err i (Lp.memLp g)).const_mul 2) ((d.int_sq i (d.sq i)).const_mul 2)]
    apply integral_mono (d.int_sq i (Lp.memLp g))
      (((d.int_err i (Lp.memLp g)).const_mul 2).add ((d.int_sq i (d.sq i)).const_mul 2))
    intro y
    change l i y * (g y)^2 ≤ 2 * (l i y * (g y - h i y)^2) + 2 * (l i y * (h i y)^2)
    linarith [mul_nonneg (d.pos i y) (sq_nonneg (g y - 2 * h i y))]
  nlinarith [sq_nonneg (‖g‖-1/2)]

theorem cont (i : ι) : Continuous (loss l h i) := by
  rw [show loss l h i = _ from funext (d.distance i)]
  exact ((d.res i).continuous.sub continuous_const).norm.pow 2

theorem convex (i : ι) : ConvexOn ℝ Set.univ (loss l h i) := by
  rw [show loss l h i = _ from funext (d.distance i)]
  exact convex_sq _ _ _ _
end Data
end MainPaper.Budget
