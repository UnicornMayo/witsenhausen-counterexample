import MBudgetBase
import Mathlib.Analysis.Convex.Function

/-! The squared norm of an affine residual is convex. Simultaneous
upper bounds on any such family form a convex set of budgets. -/
noncomputable section
namespace MainPaper.Budget
set_option maxHeartbeats 1200000

theorem convex_sq (H K : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (T : H →L[ℝ] K) (k : K) :
    ConvexOn ℝ Set.univ (fun x => ‖T x - k‖^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have he : T (a • x + b • y) - k = a • (T x-k) + b • (T y-k) := by
    rw [map_add,map_smul,map_smul,smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  dsimp only
  rw [he,smul_eq_mul,smul_eq_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb]
  have hi := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖T x-k‖ - ‖T y-k‖))
  have ht := congrArg (fun t => t * (a*‖T x-k‖^2 + b*‖T y-k‖^2)) hab
  linarith only [hi,ht]

theorem convex_budgets {H ι : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : ι → H → ℝ) (hv : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    Convex ℝ {x : ι → ℝ | ∃ g : H, ∀ i, f i g ≤ x i} := by
  rintro x ⟨g,hg⟩ y ⟨h,hh⟩ a b ha hb hab
  refine ⟨a • g + b • h,fun i => ?_⟩
  exact ((hv i).2 (Set.mem_univ g) (Set.mem_univ h) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hg i) ha) (mul_le_mul_of_nonneg_left (hh i) hb))

#print axioms convex_sq
#print axioms convex_budgets
end MainPaper.Budget
