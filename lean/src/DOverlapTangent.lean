import DOverlapScore

/-! Integrate the exponential tangent at the conditional mean and the
log-Gaussian tangent at a prescribed residual simultaneously. -/
noncomputable section
namespace AppendixD.Overlap
open MeasureTheory Real Set AppendixA Bayes
set_option maxHeartbeats 1600000

def moment (μ : Measure ℝ) (S : ℝ → ℝ) (k z : ℝ) :=
  ∫ x, exp (k*(S x-z)) ∂μ

theorem tangent (s m y z c r : ℝ) :
    exp (r*(m-z))*(phi (y-s)+r*(s*phi (y-s)-m*phi (y-s))) ≤
    phi 0*exp (c^2/2-c*(y-z))*exp ((c+r)*(s-z)) := by
  calc
    _ = exp (r*(m-z))*(r*(s-m)+1)*phi (y-s) := by ring
    _ ≤ exp (r*(m-z))*exp (r*(s-m))*phi (y-s) := by
      gcongr
      · unfold phi; positivity
      exact add_one_le_exp _
    _ = exp (r*(s-z)-(y-s)^2/2) / √(2*π) := by
      unfold phi
      rw [← mul_div_assoc,← exp_add,← exp_add]
      congr 2
      ring
    _ ≤ exp (c^2/2-c*(y-z)+(c+r)*(s-z)) / √(2*π) := by
      gcongr
      nlinarith [sq_nonneg (y-s-c)]
    _ = _ := by
      rw [exp_add]
      unfold phi
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,zero_div,exp_zero]
      ring

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ → ℝ}

theorem exp_mean (hm : 0 < μ univ) (hs : Measurable S) (y z c r k : ℝ)
    (hk : c+r = k) (hi : Integrable (fun x => exp (k*(S x-z))) μ) :
    exp (r*(mean μ S y-z))*den μ S y ≤
    phi 0*exp (c^2/2-c*(y-z))*moment μ S k z := by
  subst k
  have li : Integrable (lk S y) μ := lk_int hs y
  have hh := integral_mono
    ((li.add (((first_int hs y).sub (li.const_mul (mean μ S y))).const_mul r)).const_mul
      (exp (r*(mean μ S y-z)))) (hi.const_mul (phi 0*exp (c^2/2-c*(y-z))))
    (fun x => tangent (S x) (mean μ S y) y z c r)
  rw [integral_const_mul,integral_const_mul,integral_add' li
    (((first_int hs y).sub (li.const_mul (mean μ S y))).const_mul r),integral_const_mul,
    integral_sub' (first_int hs y) (li.const_mul (mean μ S y)),integral_const_mul,
    ← mean_mul hm hs] at hh
  change exp _ * (den μ S y + r*(mean μ S y*den μ S y-mean μ S y*den μ S y)) ≤ _ at hh
  rwa [sub_self,mul_zero,add_zero] at hh

theorem geometric {a b p q l r f X Y U V : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b = 1) (hp : 0 < p) (hq : 0 < q) (hf : 0 < f)
    (hl : exp X*p ≤ f*exp U*l) (hr : exp Y*q ≤ f*exp V*r) :
    exp (X*a+Y*b)*(p^a*q^b) ≤ f*exp (U*a+V*b)*(l^a*r^b) := by
  have hh := mul_le_mul (rpow_le_rpow (mul_pos (exp_pos X) hp).le hl ha.le)
    (rpow_le_rpow (mul_pos (exp_pos Y) hq).le hr hb.le)
    (rpow_nonneg (mul_pos (exp_pos Y) hq).le _)
    (rpow_nonneg ((mul_pos (exp_pos X) hp).le.trans hl) _)
  have h₁ : 0 ≤ l := nonneg_of_mul_nonneg_right
    ((mul_pos (exp_pos X) hp).le.trans hl) (mul_pos hf (exp_pos U))
  have h₂ : 0 ≤ r := nonneg_of_mul_nonneg_right
    ((mul_pos (exp_pos Y) hq).le.trans hr) (mul_pos hf (exp_pos V))
  rw [mul_rpow (exp_pos X).le hp.le,mul_rpow (exp_pos Y).le hq.le,
    mul_rpow (mul_pos hf (exp_pos U)).le h₁,mul_rpow (mul_pos hf (exp_pos V)).le h₂,
    mul_rpow hf.le (exp_pos U).le,mul_rpow hf.le (exp_pos V).le] at hh
  rw [exp_add,exp_add,exp_mul,exp_mul,exp_mul,exp_mul,
    show f*(exp U^a*exp V^b) = f^a*f^b*exp U^a*exp V^b by
      rw [← Real.rpow_add hf,hab,Real.rpow_one]; ring]
  linarith only [hh]

def kappa (a b d : ℝ) := a*b*d-1/d

theorem weighted {ν : Measure ℝ} [IsFiniteMeasure ν] {T : ℝ → ℝ}
    (hm : 0 < μ univ) (hn : 0 < ν univ) (hs : Measurable S) (ht : Measurable T)
    {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) (hd : 0 < d)
    (hl : Integrable (fun x => exp (kappa a b d/a*(S x-0))) μ)
    (hr : Integrable (fun x => exp (-kappa a b d/b*(T x-d))) ν) (y : ℝ) :
    (mean ν T y-mean μ S y)*(den μ S y^a*den ν T y^b) ≤
    d*phi 0*exp (-(a*b*d^2)/2)*
      (moment μ S (kappa a b d/a) 0 ^ a*moment ν T (-kappa a b d/b) d ^ b) := by
  have hL := exp_mean hm hs y 0 (b*d) (-1/(a*d)) _
    (by unfold kappa; field_simp; ring) hl
  have hR := exp_mean hn ht y d (-a*d) (1/(b*d)) _
    (by unfold kappa; field_simp; ring) hr
  have h0 : 0 < phi 0 := by unfold phi; positivity
  have hh := geometric ha hb hab (pos hm hs y) (pos hn ht y) h0 hL hR
  have e₁ : -1/(a*d)*(mean μ S y-0)*a+1/(b*d)*(mean ν T y-d)*b =
      (mean ν T y-mean μ S y-d)/d := by field_simp; ring
  have e₂ : ((b*d)^2/2-b*d*(y-0))*a+((-a*d)^2/2- -a*d*(y-d))*b =
      -(a*b*d^2)/2 := by linear_combination a*b*d^2/2*hab
  rw [e₁,e₂] at hh
  have hc : mean ν T y-mean μ S y ≤ d*exp ((mean ν T y-mean μ S y-d)/d) := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact le_trans (by field_simp; linarith) (add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (rpow_nonneg (pos hm hs y).le a) (rpow_nonneg (pos hn ht y).le b))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hh hd.le]

end AppendixD.Overlap
