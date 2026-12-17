import EHCExp
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Scalar constants in polynomial exponential normalization.
The scalar is an exact dyadic. The negative branch computes a
reciprocal after exponentiation to retain relative accuracy. -/
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

open R Real Set

def exp64 (a : R) : R :=
  (sum (fun i => (a.pow i).div i.factorial) 64).widen ((z 3).div (64:ℕ).factorial)

def positiveExp (t : ℤ) : R :=
  (exp64 ((R.point t).div 128)).pow 128

def scalar (t : ℤ) : R :=
  if t=0 then z 1 else if t<0 then (positiveExp (-t)).inv else positiveExp t

noncomputable section

theorem taylor64 {x : ℝ} (h₀ : 0 < x) (h₁ : x ≤ 1) :
    |exp x - ∑ i ∈ Finset.range 64, x^i/(i.factorial:ℝ)| ≤ 3/((64:ℕ).factorial:ℝ) := by
  have hI (n : ℕ) : iteratedDeriv n exp = exp := by
    rw [iteratedDeriv_eq_iterate,iter_deriv_exp]
  have he : taylorWithinEval exp 63 (uIcc 0 x) 0 x =
      ∑ i ∈ Finset.range 64, x^i/(i.factorial:ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h₀.ne)
      (show ContDiffAt ℝ i exp 0 by fun_prop) left_mem_uIcc,hI,smul_eq_mul,sub_zero,exp_zero]
    ring
  obtain ⟨z,hz,hf⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f:=exp) (n:=63) h₀.ne (by fun_prop)
  have hez : exp z ≤ 3 := (exp_le_exp.mpr
    (hz.2.le.trans (max_le (by norm_num) h₁))).trans exp_one_lt_three.le
  rw [←he,hf,hI,sub_zero,abs_div,abs_mul,abs_pow,abs_of_pos (exp_pos _),abs_of_pos h₀,
    abs_of_pos (by positivity : 0 < ((63+1:ℕ).factorial:ℝ))]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ h₀.le h₁)).trans hez) (by positivity)

theorem positive_exp {t : ℤ} (h₀ : 0 < t) (h₁ : t ≤ 128*D) :
    Hit (positiveExp t) (exp (val t)) := by
  have hp : 0 < val t := div_pos (by exact_mod_cast h₀) D_real
  have hu : val t ≤ 128 := (div_le_iff₀ D_real).mpr (by exact_mod_cast h₁)
  have hh : Hit ((R.point t).div 128) (val t/128) := by
    simpa using (Numeric.point t).div (show 0 < 128 by decide)
  have hv : Hit ((z 3).div (64:ℕ).factorial) (3/((64:ℕ).factorial:ℝ)) := by
    simpa only [Nat.cast_ofNat] using (whole 3).div (Nat.factorial_pos 64)
  have ht : Hit (exp64 ((R.point t).div 128)) (exp (val t/128)) :=
    Hit.widen (Hit.sum _ (fun i _ => (hh.pow i).div (Nat.factorial_pos i))) hv
      (taylor64 (by positivity) (by linarith))
  have hs := ht.pow 128
  rw [←exp_nat_mul,show (↑(128:ℕ):ℝ)*(val t/128)=val t by norm_num;ring] at hs
  exact hs

theorem scalar_hit {t : ℤ} (h : |t| ≤ 128*D) : Hit (scalar t) (exp (val t)) := by
  unfold scalar
  split
  next ht => subst t;rw [show val 0=0 by simp [val],exp_zero];exact one
  next ht =>
    split
    next hn =>
      have hh := positive_exp (neg_pos.mpr hn) ((neg_le_abs t).trans h)
      have hv : 0 < val (-t) := div_pos (by exact_mod_cast neg_pos.mpr hn) D_real
      have hi := hh.inv (one_le_exp_iff.mpr hv.le)
      rw [one_div,←exp_neg,show -val (-t)=val t by simp [val,neg_div]] at hi
      exact hi
    next hn =>
      exact positive_exp (lt_of_le_of_ne (not_lt.mp hn) (Ne.symm ht))
        ((le_abs_self t).trans h)

#print axioms scalar_hit
end
end AppendixE.Series.Numeric
