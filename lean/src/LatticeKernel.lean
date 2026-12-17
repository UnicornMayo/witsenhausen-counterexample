import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

noncomputable section
namespace AppendixC
open Real

lemma epsilon_bound {h : ℝ} (hh : 0 < h) (hsm : h ≤ 1/12) :
    7 / (exp (π / (3*h)) - 1) < 1 / 40000 := by
  have ha : 12 + 16*(35/1000) ≤ π / (3*h) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [pi_gt_d2]
  have hb : (2718 / 1000 : ℝ) ^ 12 ≤ exp 12 := by
    have ht : exp 12 = exp 1 ^ 12 := by norm_num [← exp_nat_mul]
    rw [ht]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  have hd : (1035/1000 : ℝ)^16 ≤ exp (16*(35/1000)) := by
    rw [show exp (16*(35/1000)) = exp (35/1000)^16 by norm_num [← exp_nat_mul]]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (35/1000)]) _
  have hc : 280001 < exp (π / (3*h)) := by
    apply lt_of_lt_of_le _ (exp_le_exp.mpr ha)
    rw [exp_add]
    exact lt_of_lt_of_le (by norm_num : (280001:ℝ) < (2718/1000)^12 * (1035/1000)^16)
      (mul_le_mul hb hd (by norm_num) (exp_pos _).le)
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma cos23 {t : ℝ} (ht : |t| ≤ 2/3) : 7/9 ≤ cos t := by
  have hs : t^2 ≤ (2/3:ℝ)^2 := sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ)<2/3)]; exact ht)
  linarith [one_sub_sq_div_two_le_cos (x:=t)]

private lemma cosine {t : ℝ} (ht : |t| ≤ 121/100) : 1/3 ≤ cos t := by
  have hs : t^2 ≤ (121/100:ℝ)^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ)<121/100)]; exact ht)
  have hc : 8169/10000 ≤ cos (t/2) := by linarith [one_sub_sq_div_two_le_cos (x:=t/2)]
  have hd := Real.cos_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at hd
  nlinarith

/-- Beyond |u| = 1.63 the exponential damps the phase error.
The inequality 1+x ≤ exp x replaces a maximization by differentiation. -/
private lemma phase_error {u s c : ℝ} (hu : 163/100 ≤ |u|) (hs : |s| ≤ 1/6)
    (hc' : c ≤ exp 5) :
    c * exp (-u^2) * exp (s^2) * ((|u|-163/100)/3) ≤ 4/9 := by
  have hs2 : s^2 ≤ (1/6:ℝ)^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/6)]; exact hs)
  have h1 : 326/100 * (|u| - 163/100) ≤ exp (326/100 * (|u| - 163/100) - 1) := by
    linarith [add_one_le_exp (326/100 * (|u| - 163/100) - 1)]
  have h2 : 5 + -u^2 + s^2 + (326/100 * (|u| - 163/100) - 1) ≤ 1+1/5+1/5 := by
    nlinarith [sq_nonneg (|u|-163/100), sq_abs u]
  have h3 : exp (1+1/5+1/5) ≤ 17/4 := by
    have h4 : exp (1/5) ≤ 5/4 :=
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    rw [exp_add, exp_add]
    exact (mul_le_mul (mul_le_mul exp_one_lt_d9.le h4 (exp_pos _).le (by norm_num))
      h4 (exp_pos _).le (by norm_num)).trans (by norm_num)
  have h5 : c * exp (-u^2) * exp (s^2) * (326/100 * (|u| - 163/100)) ≤ 17/4 := by
    apply le_trans _ ((exp_le_exp.mpr h2).trans h3)
    rw [exp_add, exp_add, exp_add]
    exact mul_le_mul (by gcongr) h1 (by linarith) (by positivity)
  linarith only [h5]

theorem summand_lower {a u s c : ℝ} (ha : |a| ≤ 4) (hs : |s| ≤ 1/6)
    (hc : 0 ≤ c) (hc' : c ≤ exp 5) :
    (1 + c * exp (-u^2))/3 ≤
      cos (a*s) + c * exp (-u^2) * exp (s^2) * cos ((a-2*u)*s) := by
  have hcos := cos23 (t:=a*s) (by rw [abs_mul]; nlinarith [abs_nonneg s])
  have hm : 0 ≤ c * exp (-u^2) := by positivity
  have hph : |(a-2*u)*s| ≤ (4+2*|u|)*(1/6) := by
    rw [abs_mul]
    apply mul_le_mul _ hs (abs_nonneg _) (by positivity)
    have h := abs_sub a (2*u)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith
  have he := le_mul_of_one_le_right hm (one_le_exp (sq_nonneg s))
  by_cases hp : |(a-2*u)*s| ≤ 121/100
  · linarith [mul_le_mul_of_nonneg_left (cosine hp) (mul_nonneg hm (exp_pos (s^2)).le)]
  have h := abs_cos_sub_cos_le (121/100) |(a-2*u)*s|
  rw [cos_abs, abs_of_neg (by linarith : 121/100 - |(a-2*u)*s| < 0)] at h
  have hq : 1/3 - (|u|-163/100)/3 ≤ cos ((a-2*u)*s) := by
    linarith [(abs_le.mp h).2, cosine (t:=121/100) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hm (exp_pos (s^2)).le),
    phase_error (u:=u) (by linarith) hs hc']

variable {ι : Type*} [Fintype ι] [Nonempty ι]

structure Kernel (ι : Type*) where
  β : ℝ
  w : ι → ℝ
  a : ι → ℝ
  c : ι → ℝ
  βlo : 1/2 ≤ β
  βhi : β ≤ 1
  wpos : ∀ i, 0 < w i
  ale : ∀ i, |a i| ≤ 4
  clo : ∀ i, 0 ≤ c i
  chi : ∀ i, c i ≤ exp 5

namespace Kernel

variable (k : Kernel ι)

def den (x : ℝ) : ℝ := ∑ i, k.w i * exp (k.a i*x) * (1 + k.c i * exp (-(x+k.a i)^2))

def value (x : ℝ) : ℝ := exp (-k.β*x^2) / k.den x

def denC (z : ℂ) : ℂ :=
  ∑ i, (k.w i : ℂ) * (Complex.exp (k.a i*z) + k.c i * Complex.exp (k.a i*z - (z+k.a i)^2))

def valueC (z : ℂ) : ℂ := Complex.exp (-(k.β:ℂ)*z^2) / k.denC z

omit [Nonempty ι] in
lemma denC_real (x : ℝ) : k.denC x = (k.den x : ℂ) := by
  unfold denC den
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_eq_add_neg, Complex.exp_add]
  ring

omit [Nonempty ι] in
lemma valueC_real (x : ℝ) : k.valueC x = (k.value x : ℂ) := by
  unfold valueC value
  rw [denC_real]
  push_cast
  rfl

lemma den_pos (x : ℝ) : 0 < k.den x := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  have := k.wpos i
  have := k.clo i
  positivity

lemma value_pos (x : ℝ) : 0 < k.value x := div_pos (exp_pos _) (k.den_pos x)

omit [Nonempty ι] in
lemma den_lower (z : ℂ) (hs : |z.im| ≤ 1/6) : k.den z.re / 3 ≤ (k.denC z).re := by
  unfold denC den
  rw [Finset.sum_div, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left
    (summand_lower (u:=z.re+k.a i) (k.ale i) hs (k.clo i) (k.chi i))
    (mul_nonneg (k.wpos i).le (exp_pos (k.a i*z.re)).le)
  have h1 : ((k.a i:ℂ)*z - (z+k.a i)^2).re =
      k.a i*z.re + (-(z.re+k.a i)^2) + z.im^2 := by simp [sq]; ring
  have h2 : ((k.a i:ℂ)*z - (z+k.a i)^2).im =
      (k.a i - 2*(z.re+k.a i))*z.im := by simp [sq]; ring
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.add_re, Complex.exp_re, h1, h2,
    Complex.mul_im, exp_add]
  linarith only [h]

lemma den_ne (z : ℂ) (hs : |z.im| ≤ 1/6) : k.denC z ≠ 0 := by
  intro he
  have h := k.den_lower z hs
  rw [he, Complex.zero_re] at h
  linarith [k.den_pos z.re]

lemma analytic (z : ℂ) (hs : |z.im| ≤ 1/6) : DifferentiableAt ℂ k.valueC z := by
  unfold valueC
  apply DifferentiableAt.div _ _ (k.den_ne z hs)
  · fun_prop
  · unfold denC
    fun_prop

lemma strip_exact (z : ℂ) (hs : |z.im| ≤ 1/6) :
    ‖k.valueC z‖ ≤ 3 * exp (1/36) * k.value z.re := by
  have hd := (k.den_lower z hs).trans (Complex.re_le_norm _)
  have hs2 : z.im^2 ≤ (1/6:ℝ)^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/6)]; exact hs)
  have hb : k.β*z.im^2 ≤ 1/36 := by nlinarith [k.βhi, sq_nonneg z.im]
  have he := exp_le_exp.mpr hb
  have h1 : (-(k.β:ℂ)*z^2).re = -k.β*z.re^2+k.β*z.im^2 := by simp [sq]; ring
  unfold valueC value
  rw [norm_div, Complex.norm_exp, h1, exp_add, ← mul_div_assoc]
  have hp := k.den_pos z.re
  have hp' : 0 < ‖k.denC z‖ := by linarith
  rw [div_le_div_iff₀ hp' hp]
  nlinarith only [mul_le_mul_of_nonneg_right he (mul_nonneg (exp_pos (-k.β*z.re^2)).le hp.le),
    mul_le_mul_of_nonneg_left hd (mul_nonneg (exp_pos (-k.β*z.re^2)).le (exp_pos (1/36)).le)]

lemma strip (z : ℂ) (hs : |z.im| ≤ 1/6) : ‖k.valueC z‖ ≤ 7/2 * k.value z.re := by
  have he : exp (1/36) ≤ 7/6 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  exact (k.strip_exact z hs).trans (mul_le_mul_of_nonneg_right (by linarith) (k.value_pos _).le)


lemma decay : ∃ A : ℝ, 0 < A ∧ ∀ x, k.value x ≤ A / (1+x^2) := by
  let i := Classical.arbitrary ι
  have hw := k.wpos i
  refine ⟨4 * exp 16 / k.w i, by positivity, fun x => ?_⟩
  have hd : k.w i * exp (k.a i*x) ≤ k.den x := by
    have h : ∀ j, 0 ≤ k.w j * exp (k.a j*x) * (1 + k.c j * exp (-(x+k.a j)^2)) := by
      intro j
      have := k.clo j
      have := k.wpos j
      positivity
    apply le_trans _ (Finset.single_le_sum (f:=fun j =>
      k.w j * exp (k.a j*x) * (1 + k.c j * exp (-(x+k.a j)^2))) (fun j _ => h j)
      (Finset.mem_univ i))
    have := k.clo i
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have hsq : (k.a i)^2 ≤ 4^2 := sq_le_sq.mpr (by simpa using k.ale i)
  have hq : -k.β*x^2 - k.a i*x ≤ 16 - x^2/4 := by
    nlinarith [sq_nonneg (x/2 + k.a i), mul_le_mul_of_nonneg_right k.βlo (sq_nonneg x)]
  calc
    k.value x ≤ exp (-k.β*x^2) / (k.w i * exp (k.a i*x)) :=
      div_le_div_of_nonneg_left (exp_pos _).le (by positivity) hd
    _ = exp (-k.β*x^2 - k.a i*x) / k.w i := by rw [exp_sub]; ring
    _ ≤ exp (16 - x^2/4) / k.w i := by gcongr
    _ ≤ _ := by
      rw [exp_sub]
      have h : 1+x^2 ≤ 4 * exp (x^2/4) := by linarith [add_one_le_exp (x^2/4)]
      field_simp
      linarith

end Kernel
end AppendixC
