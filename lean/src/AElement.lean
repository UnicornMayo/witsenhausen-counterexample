import ABase
import AExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
open Real
namespace AppendixA

theorem coeff_pos (t : ℝ) (ht : 0 < t) (hu : t ≤ 0.46) : 0 < coeff t := by
  unfold coeff
  nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 0.46-t by linarith)]

theorem coeff_le (t : ℝ) (ht : 0 < t) (_hu : t ≤ 0.46) : coeff t ≤ 1.11 := by
  unfold coeff
  linarith only [mul_nonneg (sq_nonneg (t-0.2375)) (show 0 ≤ 16*t+1.9 by linarith)]

theorem exp_three (v : ℝ) : 1+v+v^2/2+v^3/6 ≤ exp v := by
  let f : ℝ → ℝ := fun x => exp x - (1+x+x^2/2+x^3/6)
  let g : ℝ → ℝ := fun x => exp x - (1+x+x^2/2)
  let j : ℝ → ℝ := fun x => exp x - (1+x)
  have df (x : ℝ) : HasDerivAt f (g x) x := by
    unfold f g
    convert! (Real.hasDerivAt_exp x).sub (((hasDerivAt_id' x).const_add 1 |>.add
      (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 3).div_const 6)) using 1
    ring
  have dg (x : ℝ) : HasDerivAt g (j x) x := by
    unfold g j
    convert! (Real.hasDerivAt_exp x).sub (((hasDerivAt_id' x).const_add 1).add
      (((hasDerivAt_id' x).pow 2).div_const 2)) using 1
    ring
  exact sub_nonneg.mp (Exponential.second df dg (by simp [f]) (by simp [g])
    (fun x => sub_nonneg.mpr (by linarith only [Real.add_one_le_exp x])) v)

theorem exp_small {q : ℝ} (ha : 0 ≤ q) (hb : q ≤ 0.106) : Real.exp q - 1 ≤ 1.055*q := by
  have h := exp_three (-q)
  rw [exp_neg] at h
  have h' : 1 ≤ (1+1.055*q)*(Real.exp q)⁻¹ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+1.055*q))
    have h1 := mul_nonneg (show 0 ≤ 0.106-q by linarith) ha
    have h2 := mul_nonneg h1 ha
    have h3 := mul_nonneg h2 ha
    linarith only [ha,h1,h2,h3,mul_nonneg h1 (show 0 ≤ 0.106-q by linarith), mul_nonneg (sq_nonneg q) ha]
  rw [← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at h'
  linarith
end AppendixA

namespace AppendixA

theorem cosh_bound (h : ℝ) : (Real.cosh h-1)*(1-h^2/12) ≤ h^2/2 := by
  let f := fun x : ℝ => (x^2-12)*cosh x+5*x^2+12
  let g := fun x : ℝ => (x^2-12)*sinh x+2*x*cosh x+10*x
  let j := fun x : ℝ => (x^2-10)*cosh x+4*x*sinh x+10
  let k := fun x : ℝ => (x^2-6)*sinh x+6*x*cosh x
  let l := fun x : ℝ => x^2*cosh x+8*x*sinh x
  have df (x : ℝ) : HasDerivAt f (g x) x := by
    have v := hasDerivAt_id' x
    refine (((((v.pow 2).sub_const 12).mul (hasDerivAt_cosh x)).add
      ((v.pow 2).const_mul 5)).add_const 12).congr_deriv ?_
    simp only [g,Pi.pow_apply]; ring
  have dg (x : ℝ) : HasDerivAt g (j x) x := by
    have v := hasDerivAt_id' x
    refine (((((v.pow 2).sub_const 12).mul (hasDerivAt_sinh x)).add
      ((v.const_mul 2).mul (hasDerivAt_cosh x))).add (v.const_mul 10)).congr_deriv ?_
    simp only [j,Pi.pow_apply]; ring
  have dj (x : ℝ) : HasDerivAt j (k x) x := by
    have v := hasDerivAt_id' x
    refine (((((v.pow 2).sub_const 10).mul (hasDerivAt_cosh x)).add
      ((v.const_mul 4).mul (hasDerivAt_sinh x))).add_const 10).congr_deriv ?_
    simp only [k,Pi.pow_apply]; ring
  have dk (x : ℝ) : HasDerivAt k (l x) x := by
    have v := hasDerivAt_id' x
    refine ((((v.pow 2).sub_const 6).mul (hasDerivAt_sinh x)).add
      ((v.const_mul 6).mul (hasDerivAt_cosh x))).congr_deriv ?_
    simp only [l,Pi.pow_apply]; ring
  have hl (x : ℝ) : 0 ≤ l x := by
    have ha : 0 ≤ x * sinh x := by
      rcases le_total 0 x with ha | ha
      · exact mul_nonneg ha (Real.sinh_nonneg_iff.mpr ha)
      · have hb := Real.sinh_nonneg_iff.mpr (neg_nonneg.mpr ha)
        rw [Real.sinh_neg] at hb
        exact mul_nonneg_of_nonpos_of_nonpos ha (neg_nonneg.mp hb)
    unfold l
    linarith only [ha, mul_nonneg (sq_nonneg x) (Real.cosh_pos x).le]
  have hj := Exponential.second dj dk (by norm_num [j]) (by norm_num [k]) hl
  have hf := Exponential.second df dg (by norm_num [f]) (by norm_num [g]) hj h
  unfold f at hf
  linarith only [hf]

theorem cosh_upper {h : ℝ} (_hh : h^2 ≤ 1) : (Real.cosh h-1)*(1-h^2/12) ≤ h^2/2 :=
  cosh_bound h

end AppendixA
