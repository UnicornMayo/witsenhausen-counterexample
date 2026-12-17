import ESeriesHeatMove

/-! Uniform pointwise tail. The comparison requires only upper bounds
on the shift, the relative variance change and the last two powers. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {a b A₀ B₀ r : ℝ} {n k : ℕ}

theorem Small.error (h : Small a b A₀ B₀ n k)
    (hr : 0 < r) (hb : b=r^2-1) (x : ℝ) :
    |ψ k ((x-a)/r)/r^(k+1) - ∑ i ∈ Finset.range (n+1), P a b i * ψ (i+k) x| ≤
      phi 0 * tail a b A₀ B₀ n k := by
  let F (i : ℕ) := P a b i * ψ (i+k) x
  have hS : HasSum F (ψ k ((x-a)/r)/r^(k+1)) := h.component hr hb x
  have hT := hS.summable.sum_add_tsum_nat_add (n+1)
  rw [hS.tsum_eq] at hT
  have hs := (summable_nat_add_iff (n+1)).mpr hS.summable
  rw [←hT,add_sub_cancel_left,←Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  refine le_trans (Summable.tsum_le_tsum (g:=fun i => phi 0 * cost a b k (i+(n+1)))
    ?_ hs.norm (((summable_nat_add_iff (n+1)).mpr h.sum.1).mul_left _)) ?_
  · intro i
    unfold F
    rw [Real.norm_eq_abs,abs_mul,cost,mul_left_comm (phi 0)]
    exact mul_le_mul_of_nonneg_left (psi_bound _ _) (abs_nonneg _)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.sum.2 (phi_pos _).le

theorem psi_cont (n : ℕ) : Continuous (ψ n) :=
  continuous_iff_continuousAt.mpr fun x => (dpsi n x).continuousAt

theorem center_int (d L : ℝ) (n : ℕ) :
    Integrable (fun t => Space.K t * ψ n ((t+L)/d)) volume := by
  apply Integrable.mono' (Space.K1_int.mul_const (phi 0 * μ n))
  · exact (Space.K_cont.mul ((psi_cont n).comp
      ((continuous_id'.add_const L).div_const d))).aestronglyMeasurable
  exact .of_forall fun t => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Space.K_pos _)]
    exact mul_le_mul_of_nonneg_left (psi_bound _ _) (Space.K_pos _).le

theorem constant : π*phi 0 = √(π/2) := by
  unfold phi
  norm_num only [zero_pow,neg_zero,zero_div,exp_zero]
  rw [←sq_eq_sq₀ (by positivity) (by positivity),sq_sqrt (by positivity)]
  field_simp
  rw [sq_sqrt (by positivity)]

#print axioms Small.error
end AppendixE.Series.Thermal
