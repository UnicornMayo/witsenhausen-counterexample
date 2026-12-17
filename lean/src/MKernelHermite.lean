import FSpreadHermite

/-! Relate the Hermite normalization of Proposition 2.2 to Appendix F
and evaluate the correction term by Gaussian orthogonality. -/
noncomputable section
namespace MainPaper.Kernel
open MeasureTheory AppendixA AppendixE.Series AppendixF.Spread

theorem phi_deriv (j : ℕ) :
    iteratedDeriv j phi = fun z => (-1 : ℝ)^j * ψ j z := by
  induction j with
  | zero => ext z; simp [ψ, H]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    ext z
    rw [((dpsi j z).const_mul ((-1 : ℝ)^j)).deriv, pow_succ]
    ring

theorem hermite_formula (j : ℕ) (z : ℝ) :
    H j z = (-1 : ℝ)^j * iteratedDeriv j phi z / phi z := by
  rw [phi_deriv, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, ψ,
    mul_div_cancel_left₀ _ (phi_pos z).ne']

theorem correction_formula (j : ℕ) (z : ℝ) :
    deriv (H (j+1)) z * phi z = ((j : ℝ)+1) * ψ j z := by
  rw [(dH j z).deriv, ψ]
  ring

theorem dH_zero (z : ℝ) : deriv (H 0) z = 0 := deriv_const z (1 : ℝ)

private theorem correction_succ (j : ℕ) (z : ℝ) :
    z * deriv (H (j+1)) z * phi z = ((j : ℝ)+1) * (ψ j z * H 1 z) := by
  rw [mul_assoc, correction_formula, H]
  ring

theorem correction_int (j : ℕ) :
    Integrable (fun z => z * deriv (H j) z * phi z) volume := by
  cases j with
  | zero => simp [dH_zero]
  | succ j =>
    simp_rw [correction_succ]
    exact (pair_good j 1).1.const_mul _

theorem correction (j : ℕ) :
    (∫ z, z * deriv (H j) z * phi z) = if j = 2 then (2 : ℝ) else 0 := by
  cases j with
  | zero => simp [dH_zero]
  | succ j =>
    simp_rw [correction_succ]
    rw [integral_const_mul, hermite_orthogonal]
    by_cases hj : j = 1
    · subst j
      norm_num
    · have hs : j + 1 ≠ 2 := by omega
      simp [hj,hs]

#print axioms hermite_formula
#print axioms correction_formula
#print axioms correction_int
#print axioms correction
end MainPaper.Kernel
