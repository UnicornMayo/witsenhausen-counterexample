import EFitBase
import EFitPoly
noncomputable section
namespace AppendixE.Fit
open MeasureTheory Filter Topology Real AppendixA
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
def exp4 (z : ℝ) := 1+z+z^2/2+z^3/6+z^4/24
def exp3 (z : ℝ) := 1+z+z^2/2+z^3/6
def U (t x : ℝ) := 1+t*x+t^2*b2 x+t^3*b3 x+t^4*b4 x
def V (t x : ℝ) := t+t^2*x+t^3*b2 x+t^4*b3 x
def ker (t x : ℝ) := exp (x*t-t^2/2)
def R (t x : ℝ) := ker t x-U t x
def R' (t x : ℝ) := t*ker t x-V t x

open Free in
private theorem eight (a b c d e f g h i : ℝ) :
    Integrable (fun x => phi x*(a+b*x+c*x^2+d*x^3+e*x^4+f*x^5+g*x^6+h*x^7+i*x^8)) volume ∧
    (∫ x, phi x*(a+b*x+c*x^2+d*x^3+e*x^4+f*x^5+g*x^6+h*x^7+i*x^8)) =
      a+c+3*e+15*g+105*i := by
  have he (x : ℝ) : phi x*(a+b*x+c*x^2+d*x^3+e*x^4+f*x^5+g*x^6+h*x^7+i*x^8) =
    a*basis 0 x+b*basis 1 x+c*basis 2 x+d*basis 3 x+e*basis 4 x+f*basis 5 x+g*basis 6 x+h*basis 7 x+i*basis 8 x := by unfold basis; ring
  simp_rw [he]
  have h0 := (integ 0).const_mul a
  have h1 := (integ 1).const_mul b
  have i1 : Integrable (fun x => a*basis 0 x+b*basis 1 x) volume := h0.add h1
  have h2 := (integ 2).const_mul c
  have i2 : Integrable (fun x => a*basis 0 x+b*basis 1 x+c*basis 2 x) volume := i1.add h2
  have h3 := (integ 3).const_mul d
  have i3 : Integrable (fun x => a*basis 0 x+b*basis 1 x+c*basis 2 x+d*basis 3 x) volume := i2.add h3
  have h4 := (integ 4).const_mul e
  have i4 : Integrable (fun x => a*basis 0 x+b*basis 1 x+c*basis 2 x+d*basis 3 x+e*basis 4 x) volume := i3.add h4
  have h5 := (integ 5).const_mul f
  have i5 : Integrable (fun x => a*basis 0 x+b*basis 1 x+c*basis 2 x+d*basis 3 x+e*basis 4 x+f*basis 5 x) volume := i4.add h5
  have h6 := (integ 6).const_mul g
  have i6 : Integrable (fun x => a*basis 0 x+b*basis 1 x+c*basis 2 x+d*basis 3 x+e*basis 4 x+f*basis 5 x+g*basis 6 x) volume := i5.add h6
  have h7 := (integ 7).const_mul h
  have i7 : Integrable (fun x => a*basis 0 x+b*basis 1 x+c*basis 2 x+d*basis 3 x+e*basis 4 x+f*basis 5 x+g*basis 6 x+h*basis 7 x) volume := i6.add h7
  have h8 := (integ 8).const_mul i
  have i8 : Integrable (fun x => a*basis 0 x+b*basis 1 x+c*basis 2 x+d*basis 3 x+e*basis 4 x+f*basis 5 x+g*basis 6 x+h*basis 7 x+i*basis 8 x) volume := i7.add h8
  refine ⟨i8,?_⟩
  rw [integral_add i7 h8]
  rw [integral_add i6 h7]
  rw [integral_add i5 h6]
  rw [integral_add i4 h5]
  rw [integral_add i3 h4]
  rw [integral_add i2 h3]
  rw [integral_add i1 h2]
  rw [integral_add h0 h1]
  simp only [integral_const_mul]
  have m0 := mass
  have m1 := mean
  have m2 : (∫ x, basis 2 x) = 1 := by have hm := recur 0; norm_num [m0] at hm; exact hm
  have m3 : (∫ x, basis 3 x) = 0 := by have hm := recur 1; norm_num [m1] at hm; exact hm
  have m4 : (∫ x, basis 4 x) = 3 := by have hm := recur 2; norm_num [m2] at hm; exact hm
  have m5 : (∫ x, basis 5 x) = 0 := by have hm := recur 3; norm_num [m3] at hm; exact hm
  have m6 : (∫ x, basis 6 x) = 15 := by have hm := recur 4; norm_num [m4] at hm; exact hm
  have m7 : (∫ x, basis 7 x) = 0 := by have hm := recur 5; norm_num [m5] at hm; exact hm
  have m8 : (∫ x, basis 8 x) = 105 := by have hm := recur 6; norm_num [m6] at hm; exact hm
  rw [m0,m1,m2,m3,m4,m5,m6,m7,m8]; ring

private theorem poly (t k : ℝ) :
    Integrable (fun x => phi x*(V t x ^ 2 + k*U t x ^ 2)) volume ∧
    (∫ x, phi x*(V t x ^ 2 + k*U t x ^ 2)) = t^2*exp3 (t^2)+k*exp4 (t^2) := by
  let a := 1 -t^2/2 + t^4/8
  let b := t-t^3/2
  let c := t^2/2-t^4/4
  let d := t^3/6
  let e := t^4/24
  let z := 2*c
  let w := 3*d
  let q := 4*e
  have h := eight (b^2+k*a^2) (2*b*z+2*k*a*b) (z^2+2*b*w+k*(b^2+2*a*c))
    (2*b*q+2*z*w+k*(2*a*d+2*b*c)) (w^2+2*z*q+k*(2*a*e+2*b*d+c^2))
    (2*w*q+k*(2*b*e+2*c*d)) (q^2+k*(2*c*e+d^2)) (2*k*d*e) (k*e^2)
  have hu (x : ℝ) : U t x = a+b*x+c*x^2+d*x^3+e*x^4 := by
    unfold U b2 b3 b4 a b c d e; ring
  have hv (x : ℝ) : V t x = b+z*x+w*x^2+q*x^3 := by
    unfold V b2 b3 z w q b c d e; ring
  simp_rw [hu,hv]
  have he (x : ℝ) : phi x*((b + z*x + w*x^2 + q*x^3)^2+k*(a+b*x+c*x^2+d*x^3+e*x^4)^2) =
      phi x*(b^2+k*a^2 + (2*b*z+2*k*a*b)*x + (z^2+2*b*w+k*(b^2+2*a*c))*x^2 +
        (2*b*q+2*z*w+k*(2*a*d+2*b*c))*x^3 + (w^2+2*z*q+k*(2*a*e+2*b*d+c^2))*x^4 +
        (2*w*q+k*(2*b*e+2*c*d))*x^5+(q^2+k*(2*c*e+d^2))*x^6+2*k*d*e*x^7+k*e^2*x^8) := by ring
  simp_rw [he]
  refine ⟨h.1,h.2.trans ?_⟩
  unfold exp3 exp4 z w q a b c d e
  ring

private theorem mid (t k : ℝ) :
    Integrable (fun x => phi (x-t)*(t*V t x + k*U t x)) volume ∧
    (∫ x, phi (x-t)*(t*V t x + k*U t x)) = t^2*exp3 (t^2)+k*exp4 (t^2) := by
  let a := t*V t t+k*U t t
  let b := t*(t^2+t^3*t+t^4*b2 t)+k*V t t
  let c := t*(t^3/2+t^4*t/2)+k*(t^2+t^3*t+t^4*b2 t)/2
  let d := t*t^4/6+k*(t^3+t^4*t)/6
  let e := k*t^4/24
  let F := fun x => phi x*(a+b*x+c*x^2+d*x^3+e*x^4)
  have hf := eight a b c d e 0 0 0 0
  simp only [zero_mul,add_zero,mul_zero] at hf
  have he (x : ℝ) : phi (x-t)*(t*V t x + k*U t x) = F (x-t) := by
    unfold F a b c d e U V b2 b3 b4; ring
  simp_rw [he]
  rw [integral_sub_right_eq_self]
  refine ⟨hf.1.comp_sub_right _,hf.2.trans ?_⟩
  unfold exp3 exp4 a c e U V b2 b3 b4; ring

theorem shifted (x t : ℝ) : phi (x-t) = phi x*ker t x := by
  unfold phi ker
  rw [div_mul_eq_mul_div,← exp_add]
  exact congrArg (fun q => exp q / √(2*π)) (by ring)

theorem residual (t k : ℝ) :
    Integrable (fun x => phi x * (R' t x ^2+k*R t x ^2)) volume ∧
    (∫ x, phi x * (R' t x ^2+k*R t x ^2)) =
      t^2*(exp (t^2)-exp3 (t^2))+k*(exp (t^2)-exp4 (t^2)) := by
  let c := (t^2+k)*exp (t^2)
  have he (x : ℝ) : phi x * (R' t x ^2+k*R t x ^2) =
      c*phi (x-2*t)-2*(phi (x-t)*(t*V t x+k*U t x))+phi x*(V t x^2+k*U t x^2) := by
    have h : exp (t^2)*phi (x-2*t) = phi x*ker t x^2 := by
      rw [shifted]
      unfold ker
      rw [← exp_nat_mul,mul_left_comm,← exp_add]
      norm_num
      ring_nf; simp
    unfold c R' R
    rw [mul_assoc (t^2+k),h,shifted]
    ring
  have h₀ : Integrable (fun x => c*phi (x-2*t)) volume :=
    (Tail.int_phi.comp_sub_right (2*t)).const_mul c
  have h₁ := (mid t k).1.const_mul (2:ℝ)
  simp_rw [he]
  refine ⟨(h₀.sub h₁).add (poly t k).1,?_⟩
  have hi : Integrable (fun x => c*phi (x-2*t)-2*(phi (x-t)*(t*V t x+k*U t x))) volume := h₀.sub h₁
  rw [integral_add hi (poly t k).1,integral_sub h₀ h₁,
    integral_const_mul,integral_const_mul,integral_sub_right_eq_self,phi_integral,(mid t k).2,
    (poly t k).2]
  unfold c; ring

def tailK (k : ℝ) := (5+k)*5/582

theorem residual_bound {t k : ℝ} (ht : |t| ≤ 0.38) (hk : 0 ≤ k) :
    (∫ x, phi x * (R' t x ^2+k*R t x ^2)) ≤ tailK k * t^10 := by
  have hu : t^2 ≤ 0.145 := by nlinarith [sq_abs t,abs_nonneg t]
  have hp : t^2 ≤ 1 := by linarith
  have he := exp_bound' (sq_nonneg t) hp (show 0 < 7 by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have h₅ : exp (t^2)-exp4 (t^2) ≤ t^10*5/582 := by
    unfold exp4
    linarith only [he,mul_le_mul_of_nonneg_right hu (show 0 ≤ t^10 by positivity),
      mul_le_mul_of_nonneg_right hu (show 0 ≤ t^12 by positivity),show 0 ≤ t^10 by positivity]
  have h₄ : t^2*(exp (t^2)-exp3 (t^2)) ≤ 5*t^10*5/582 := by
    unfold exp3; unfold exp4 at h₅
    linarith only [mul_le_mul_of_nonneg_left h₅ (sq_nonneg t),
      mul_le_mul_of_nonneg_right hu (show 0 ≤ t^10 by positivity),show 0 ≤ t^10 by positivity]
  rw [(residual t k).2]
  unfold tailK
  linarith only [h₄,mul_le_mul_of_nonneg_left h₅ hk]

#print axioms residual_bound
end AppendixE.Fit
