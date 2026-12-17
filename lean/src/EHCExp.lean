import EHCConstants
import ESeriesHeatTaylor

/-! Fixed Taylor degree only on the negative unit interval. -/
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

open Real AppendixA Set
variable {x : ℝ} {a : R}

theorem exp_taylor (hx : x ∈ Icc (-1:ℝ) 0) :
    |exp x - ∑ i ∈ Finset.range 40, x^i/(i.factorial:ℝ)| ≤ 1/((40:ℕ).factorial:ℝ) := by
  by_cases he : (0:ℝ)=x
  · subst x
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [zero_pow hb]
    simp
  have hI (n : ℕ) : iteratedDeriv n exp = exp := by
    rw [iteratedDeriv_eq_iterate,iter_deriv_exp]
  have he' : taylorWithinEval exp 39 (uIcc 0 x) 0 x =
      ∑ i ∈ Finset.range 40, x^i/(i.factorial:ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
      (show ContDiffAt ℝ i exp 0 by fun_prop) left_mem_uIcc,hI,smul_eq_mul,sub_zero,exp_zero]
    ring
  obtain ⟨z,hz,hf⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f:=exp) (n:=39) he (by fun_prop)
  have hez : exp z ≤ 1 := exp_le_one_iff.mpr
    (hz.2.le.trans (max_le le_rfl hx.2))
  have ha : |x| ≤ 1 := abs_le.mpr ⟨hx.1,hx.2.trans (by norm_num)⟩
  rw [←he',hf,hI,sub_zero,abs_div,abs_mul,abs_pow,abs_of_pos (exp_pos _),
    abs_of_pos (by positivity : 0 < ((39+1:ℕ).factorial:ℝ))]
  exact div_le_div_of_nonneg_right (mul_le_one₀ hez (by positivity)
    (pow_le_one₀ (abs_nonneg _) ha)) (by positivity)

theorem Hit.expNeg (h : Hit a x) (hx : x ∈ Icc (-1:ℝ) 0) :
    Hit (expNeg a) (exp x) :=
  Hit.widen (Hit.sum _ (fun i _ => (h.pow i).div (Nat.factorial_pos i)))
    (one.div (Nat.factorial_pos 40)) (exp_taylor hx)

theorem Hit.density (h : Hit a x) (hx : x^2 ≤ 2) :
    Hit (p0*Numeric.expNeg (-(a*a).div 2)) (phi x) := by
  have hh : Hit (-(a*a).div 2) (-x^2/2) := by
    simpa only [_root_.sq,neg_div,Nat.cast_ofNat] using ((h.mul h).div (show 0<2 by decide)).neg
  have he : phi x = phi 0 * exp (-x^2/2) := by unfold phi;norm_num;ring
  rw [he]
  exact phi_hit.mul (hh.expNeg ⟨by linarith only [hx],by nlinarith⟩)

#print axioms Hit.density
end AppendixE.Series.Numeric
