import ESeriesHeatTaylor

/-! Integrating the uniform Hermite Taylor remainder against the
difference of the logistic kernel and the two Laplace flanks. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

def remCoeff (j : ℕ) := (∫ t : ℝ, t^j * residual t)/(j.factorial:ℝ)
def remainder (D x : ℝ) (n : ℕ) := ∫ t, residual t * ψ n (x+t/D)
def approx (D x : ℝ) (n m : ℕ) :=
  ∑ j ∈ Finset.range m, (-1:ℝ)^j * remCoeff j * ψ (n+j) x / D^j
def radius (D : ℝ) (n m : ℕ) := 2*phi 0 * (2/3)^(m+1) / D^m * μ (m+n)

theorem remainder_int (D x : ℝ) (n : ℕ) :
    Integrable (fun t => residual t * ψ n (x+t/D)) volume := by
  have hi : Integrable residual volume := Space.K1_int.sub (lap_int (by norm_num))
  have hh := psi_cont n
  have hv := res_cont
  apply Integrable.mono' (hi.abs.mul_const (phi 0*μ n))
    (show Continuous (fun t => residual t * ψ n (x+t/D)) by fun_prop).aestronglyMeasurable
  exact .of_forall fun t => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (psi_bound _ _) (abs_nonneg _)

theorem rem_jet (D x : ℝ) (n m : ℕ) :
    Integrable (fun t => residual t*jet n m x (t/D)) volume ∧
      (∫ t, residual t*jet n m x (t/D)) = approx D x n m := by
  let coeff (j : ℕ) := (-1:ℝ)^j * ψ (n+j) x / D^j / (j.factorial:ℝ)
  let F (j : ℕ) (t : ℝ) := coeff j * (t^j*residual t)
  have hi (j : ℕ) (_ : j ∈ Finset.range m) : Integrable (F j) volume :=
    (res_int j).const_mul _
  have he (t : ℝ) : residual t*jet n m x (t/D) = ∑ j ∈ Finset.range m, F j t := by
    rw [jet,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold F coeff
    rw [neg_eq_neg_one_mul (t/D),mul_pow,div_pow]
    ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,approx]
  apply Finset.sum_congr rfl
  intro j _
  unfold F coeff remCoeff
  rw [integral_const_mul]
  ring

theorem residual_error {D : ℝ} (hD : 0 < D) (x : ℝ) (n m : ℕ) (hm : 0 < m) :
    |remainder D x n-approx D x n m| ≤ radius D n m := by
  let c := phi 0 * μ (n+m) / (m.factorial:ℝ) / D^m
  have he : radius D n m = ∫ t, c * (|t|^m*lap (3/2) t) := by
    rw [integral_const_mul,absMoment (by norm_num),radius,add_comm m n]
    unfold c
    rw [show (1:ℝ)/(3/2) = 2/3 by norm_num]
    field_simp
  have hj := rem_jet D x n m
  have hi := remainder_int D x n
  rw [remainder,←hj.2,←integral_sub hi hj.1,←Real.norm_eq_abs,he]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hi.sub hj.1).norm ((absInt (by norm_num) m).const_mul c)
  intro t
  change ‖residual t*ψ n (x+t/D) - residual t*jet n m x (t/D)‖ ≤ _
  rw [Real.norm_eq_abs,←mul_sub,abs_mul]
  have ht := taylor_psi n m hm x (t/D)
  rw [abs_div,abs_of_pos hD,div_pow] at ht
  apply le_trans (mul_le_mul (res_bound _) ht (abs_nonneg _) (lap_pos _ _).le)
  unfold c
  exact le_of_eq (by ring)

#print axioms residual_error
end AppendixE.Series.Thermal
