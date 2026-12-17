import DSlopeChannel

/-! A posterior second moment for arbitrary measurable senders.
Use a positive baseline mass c and tilt by exp(−y²). This same factor
cancels from the upper bound for the numerator and the lower bound for
the denominator. No integrability of the prior action is assumed. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA
set_option maxHeartbeats 1400000
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : ℝ → ℝ}

private theorem exp_weight_int (hs : Measurable S) :
    Integrable (fun x => exp (-(S x)^2)) ν := by
  apply (integrable_const 1).mono' (by fun_prop)
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact neg_nonpos.mpr (sq_nonneg _)

theorem posterior_growth (hs : Measurable S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, (∫ x, (S x-y)^2 ∂posterior ν S y) ≤ 2*y^2+C := by
  let c := ∫ x, exp (-(S x)^2) ∂ν
  have hc : 0 < c := by
    unfold c
    rw [integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) (exp_weight_int hs),
      Function.support_eq_univ (fun _ => (exp_pos _).ne'),measure_univ]
    exact zero_lt_one
  refine ⟨2/c,by positivity,?_⟩
  intro y
  let B := phi 0*exp (-y^2)
  have hd : B*c ≤ den ν S y := by
    unfold c den
    rw [← integral_const_mul]
    apply integral_mono ((exp_weight_int hs).const_mul B) (lk_int hs y)
    intro x
    rw [lk,phi_shift]
    dsimp only [B]
    rw [mul_assoc,←exp_add]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [sq_nonneg (y+S x)])) (phi_pos _).le
  have he (x : ℝ) : lk S y x*(S x-y)^2 ≤ 2*y^2*lk S y x + 2*B := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((y-S x)^2/2-y^2)) (lk_pos S y x).le
    have hh : lk S y x * exp ((y-S x)^2/2-y^2) = B := by
      rw [lk,phi_shift,mul_assoc,←exp_add,
        show -((y-S x)^2)/2+((y-S x)^2/2-y^2) = -y^2 by ring]
    rw [hh] at h
    linarith only [h,lk_pos S y x]
  have hi := (lk_int (ν:=ν) hs y).const_mul (2*y^2)
  have hu := integral_mono (shifted_int (ν:=ν) hs y) (hi.add (integrable_const (2*B))) he
  change (∫ x, lk S y x*(S x-y)^2 ∂ν) ≤ ∫ x, 2*y^2*lk S y x + 2*B ∂ν at hu
  rw [integral_add hi (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at hu
  rw [posterior_integral hs,div_le_iff₀ (den_pos hs y)]
  refine hu.trans ?_
  change 2*y^2*den ν S y+2*B ≤ _
  rw [add_mul]
  exact add_le_add le_rfl (by rw [div_mul_eq_mul_div,le_div_iff₀ hc]; linarith only [hd])

theorem fit_growth (hs : Measurable S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |fit ν S y| ≤ K*(1+|y|) := by
  obtain ⟨C,hC,h⟩ := posterior_growth (ν:=ν) hs
  refine ⟨3+C,by positivity,?_⟩
  intro y
  have hh := h y
  rw [posterior_square hs] at hh
  have h₂ : 2*y^2+C ≤ (2+C)^2*(1+|y|)^2 := by
    have hz : 2*y^2+C ≤ (2+C)*(1+|y|)^2 := by
      linarith only [sq_abs y,abs_nonneg y,mul_nonneg hC (abs_nonneg y),
        mul_nonneg hC (sq_nonneg |y|)]
    exact hz.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  have h₃ : |fit ν S y-y| ≤ (2+C)*(1+|y|) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow]
    linarith only [hh,h₂,var_nonneg ν S (fit ν S) y]
  linarith only [h₃,abs_sub_abs_le_abs_sub (fit ν S y) y]

theorem variance_growth (hs : Measurable S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, variance ν S (fit ν S) y ≤ K*(1+y^2) := by
  obtain ⟨C,hC,h⟩ := posterior_growth (ν:=ν) hs
  refine ⟨2+C,by positivity,?_⟩
  intro y
  have hh := h y
  rw [posterior_square hs] at hh
  linarith only [hh,sq_nonneg (fit ν S y-y),mul_nonneg hC (sq_nonneg y)]

#print axioms posterior_growth
#print axioms fit_growth
#print axioms variance_growth
end AppendixD.Bayes
