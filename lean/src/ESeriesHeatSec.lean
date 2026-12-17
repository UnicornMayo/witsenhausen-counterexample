import ESeriesHeatMGF

/-! The secant recurrence, with coefficients normalized by factorials. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

theorem even_sum (n : ℕ) (f : ℕ → ℝ) (h : ∀ i, f (2*i+1)=0) :
    (∑ i ∈ Finset.range (2*n), f i) = ∑ i ∈ Finset.range n, f (2*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, Finset.sum_range_succ,Finset.sum_range_succ,
      h,add_zero,ih,Finset.sum_range_succ]

theorem C_even (i : ℕ) : iteratedDeriv (2*i) C 0 = (-1:ℝ)^i*π^(2*i) := by
  have h : ContDiff ℝ (2*i : ℕ) cos := by fun_prop
  unfold C
  rw [iteratedDeriv_comp_const_mul h,iteratedDeriv_even_cos]
  simp [mul_comm]

theorem C_odd (i : ℕ) : iteratedDeriv (2*i+1) C 0 = 0 := by
  have h : ContDiff ℝ (2*i+1 : ℕ) cos := by fun_prop
  unfold C
  rw [iteratedDeriv_comp_const_mul h,iteratedDeriv_odd_cos]
  simp

def secCoeff (i : ℕ) := M (2*i) 0/((2*i).factorial:ℝ)
def secTerm (i j : ℕ) := (-1:ℝ)^j * π^(2*j) * secCoeff (i-j) / ((2*j).factorial:ℝ)

theorem sec_zero : secCoeff 0 = π := by
  simp [secCoeff,M,integrand,Space.K_first]

theorem sec_product {i j : ℕ} (hj : j ≤ i) :
    ((2*i).choose (2*j):ℝ) * iteratedDeriv (2*j) C 0 * M (2*i-2*j) 0 /
      ((2*i).factorial:ℝ) = secTerm i j := by
  have hji : 2*j ≤ 2*i := by omega
  have he : ((2*i).choose (2*j):ℝ)*(2*j).factorial*(2*i-2*j).factorial =
      ((2*i).factorial:ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hji
  have hx : ((2*i).choose (2*j):ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hji).ne'
  rw [C_even,secTerm,secCoeff,Nat.mul_sub,←he]
  field_simp

theorem sec_step (i : ℕ) (hi : 0 < i) :
    secCoeff i = -(∑ j ∈ Finset.range i, secTerm i (j+1)) := by
  let f (j : ℕ) := ((2*i).choose j:ℝ) * iteratedDeriv j C 0 * M (2*i-j) 0
  have hf (j : ℕ) : f (2*j+1) = 0 := by simp [f,C_odd]
  have hs : (∑ j ∈ Finset.range (2*(i+1)), f j) = 0 := by
    rw [show 2*(i+1)=2*i+1+1 by omega,Finset.sum_range_succ,hf,add_zero]
    exact relation _ (by omega)
  rw [even_sum _ _ hf] at hs
  have ht : (∑ j ∈ Finset.range (i+1), secTerm i j)=0 := by
    have he := congrArg (fun x : ℝ => x / ((2*i).factorial:ℝ)) hs
    simp only [Finset.sum_div,zero_div] at he
    refine Eq.trans ?_ he
    apply Finset.sum_congr rfl
    intro j hj
    exact (sec_product (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm
  rw [Finset.sum_range_succ',show secTerm i 0=secCoeff i by simp [secTerm]] at ht
  linarith only [ht]

#print axioms sec_step
end AppendixE.Series.Thermal
