import EEndJetMul
import EEndJetExtra

/-! Exponential enclosures use the Euler limit at n = 2^64. The
relative error follows from Bernoulli's inequality, with all rounding
in the 64 squarings already charged by the jet multiplication. -/
noncomputable section
namespace AppendixE.End.Table
open Real
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000

theorem lower_Euler {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 ≤ 1+x/n) :
    (1+x/n)^n ≤ Real.exp x := by
  have he : 1+x/n ≤ Real.exp (x/n) := by linarith only [add_one_le_exp (x/n)]
  have hs := pow_le_pow_left₀ hx he n
  rwa [←exp_nat_mul,mul_div_cancel₀ _ (by positivity)] at hs

theorem Euler {x n : ℝ} {k : ℕ} (hk : 0 < k) (he : n=(k:ℝ))
    (hx : |x| ≤ 100) (hn : 10^19 ≤ n) :
    |Real.exp x-(1+x/n)^k| * 10^14 ≤ (1+x/n)^k := by
  have hp : 0 < n := by linarith
  have h₁ : -1 ≤ x/n := by rw [le_div_iff₀ hp];linarith [(abs_le.mp hx).1]
  have h₂ : x/n ≤ 1 := by rw [div_le_iff₀ hp];linarith [(abs_le.mp hx).2]
  have h₃ : (x/n)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨h₁,h₂⟩) 2
  have h₄ : x^2 ≤ 100^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₅ : (1+x/n)^k ≤ Real.exp x := by
    rw [he];apply lower_Euler hk;rw [←he];linarith
  have h₆ : (1-x/n)^k ≤ Real.exp (-x) := by
    rw [sub_eq_add_neg,←neg_div,he]
    apply lower_Euler hk;rw [←he,neg_div];linarith
  have h₇ := one_add_mul_le_pow (show -2 ≤ -(x/n)^2 by linarith) k
  rw [←he,show 1+ -(x/n)^2=(1+x/n)*(1-x/n) by ring,mul_pow] at h₇
  have h₈ : 0.999999999999999 ≤ 1+n* -(x/n)^2 := by
    rw [show n* -(x/n)^2= -(x^2/n) by field_simp]
    have hh : x^2/n ≤ 0.000000000000001 := by rw [div_le_iff₀ hp];linarith
    linarith
  have h₉ := (h₈.trans h₇).trans (mul_le_mul_of_nonneg_left h₆
    (pow_nonneg (by linarith : 0 ≤ 1+x/n) k))
  rw [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at h₉
  rw [abs_of_nonneg (sub_nonneg.mpr h₅)]
  linarith only [h₉,exp_pos x]

namespace Jet
variable {x y t : ℝ} {j k : Jet}

theorem Good.sq (ht : |t| ≤ 1) (h : j.Good t x) : j.sq.Good t (x^2) := by
  rw [pow_two]
  exact h.mul ht h

theorem Good.cube (ht : |t| ≤ 1) (h : j.Good t x) : j.cube.Good t (x^3) := by
  rw [pow_succ]
  exact (h.sq ht).mul ht h

theorem Good.pow4 (ht : |t| ≤ 1) (h : j.Good t x) : j.pow4.Good t (x^4) := by
  rw [show x^4=(x^2)^2 by ring]
  exact (h.sq ht).sq ht

theorem Good.sqpow (ht : |t| ≤ 1) (h : j.Good t x) (n : ℕ) :
    (j.sqpow n).Good t (x^(2^n)) := by
  induction n with
  | zero => simpa [Jet.sqpow] using h
  | succ n ih => rw [pow_succ,pow_mul];exact ih.sq ht

theorem Good.exp (ht : |t| ≤ 1) (h : j.Good t x) : j.exp.Good t (Real.exp x) := by
  have h₁ : (unit (2^64)).Good t (↑((2:ℕ)^64):ℝ) := by
    convert good_unit ((2:ℤ)^64) t using 1
    norm_num
  have h₂ : j.approxExp.Good t ((1+x/↑((2:ℕ)^64))^(2^64:ℕ)) :=
    ((show (unit 1).Good t 1 by simpa using good_unit 1 t).add (h.div ht h₁)).sqpow ht 64
  apply grow_good h₂
  intro hh he
  obtain ⟨hj,hg⟩ := Bool.and_eq_true_iff.mp hh
  have hs : (j.mag:ℝ) ≤ 100*S := by exact_mod_cast of_decide_eq_true hg
  have hx : |x| ≤ 100 := by
    apply le_of_mul_le_mul_right _ scale_pos'
    rw [abs_pos_right scale_pos']
    exact ((h hj).mag ht).trans hs
  have hv := Euler (by decide : 0 < (2:ℕ)^64) rfl hx (by norm_num)
  have hp := (h₂ he).mag ht
  have hk := ceil_bound j.approxExp.mag (10^14) (by norm_num)
  rw [Int.cast_pow,Int.cast_ofNat] at hk
  rw [abs_mul,abs_of_pos scale_pos',Int.cast_add,Int.cast_one]
  have aux (a b : ℝ) (h : |a-b| * 10^14 ≤ b) (hp : |b*S| ≤ (j.approxExp.mag:ℝ)) :
      |a-b| * S ≤ (↑(j.approxExp.mag/(10^14):ℤ):ℝ)+1 := by
    linarith only [mul_le_mul_of_nonneg_right h scale_pos'.le,(abs_le.mp hp).2,hk]
  exact aux _ _ hv hp

#print axioms Good.exp
end Jet
end AppendixE.End.Table
