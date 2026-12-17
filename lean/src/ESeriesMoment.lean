import ESeries
import ESeriesODE

/-! The finite moment rule used by the reference price computation.
The normalization is the density at z, and the interval has signed width d. -/
noncomputable section
namespace AppendixE.Series
open Real MeasureTheory Set
set_option maxHeartbeats 4300000
set_option maxRecDepth 8900

variable {a b r : ℝ} {c : ℕ → ℝ} {n : ℕ}

def value (c : ℕ → ℝ) (n i : ℕ) := ∑ j ∈ Finset.range (n+1), c j/((j:ℝ)+i+1)

theorem eval_rule (c : ℕ → ℝ) (n i : ℕ) :
    (∫ x in (0:ℝ)..1, poly c n x*x^i) = value c n i := by
  have hi (j : ℕ) (_ : j ∈ Finset.range (n+1)) :
      IntervalIntegrable (fun x => c j*x^j*x^i) volume (0:ℝ) 1 := by
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [poly,Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum hi,value]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_assoc,←pow_add]
  rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,zero_pow (by omega : j+i+1 ≠ 0)]
  push_cast
  ring

theorem eval_bound (h : Rec a b c n) (hr : 0 ≤ r) (he : Allow a b c n r) (i : ℕ) :
    |(∫ x in (0:ℝ)..1, expo a b x*x^i)-value c n i| ≤ r/((n:ℝ)+i+2) := by
  have hi : Continuous (fun x => expo a b x*x^i) := by unfold expo;fun_prop
  have hj : Continuous (fun x => poly c n x*x^i) := by unfold poly;fun_prop
  have hk : Continuous (fun x : ℝ => r*x^(n+1+i)) := by fun_prop
  rw [← eval_rule,←intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    ←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0:ℝ)≤1)
    _ (hk.intervalIntegrable _ _)).trans
  · rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,
      zero_pow (by omega : n+1+i+1 ≠ 0)]
    push_cast
    exact le_of_eq (by ring)
  refine .of_forall fun x hx => ?_
  rw [Real.norm_eq_abs,←sub_mul,abs_mul,abs_of_nonneg (pow_nonneg hx.1.le i),pow_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (remainder h hr he ⟨hx.1.le,hx.2⟩) (pow_nonneg hx.1.le i)

def lin (w d : ℝ) := -w*d/25
def sq (d : ℝ) := -d*d/25
def term (z w d : ℝ) (i : ℕ) :=
  (∫ x in w..w+d, (x-w)^i * γ x) / γ z
def scale (z w d : ℝ) (i : ℕ) := exp ((z^2-w^2)/50)*d^(i+1)

theorem normalize (z w d : ℝ) (i : ℕ) :
    term z w d i =
      scale z w d i*(∫ t in (0:ℝ)..1, expo (lin w d) (sq d) t*t^i) := by
  have ht := intervalIntegral.smul_integral_comp_mul_add
    (a:=(0:ℝ)) (b:=1) (fun x => (x-w)^i*γ x) d w
  rw [mul_zero,zero_add,mul_one,add_comm d w,smul_eq_mul] at ht
  have hh (x : ℝ) : (d*x+w-w)^i*γ (d*x+w) =
      (d^i*γ w)*(expo (lin w d) (sq d) x*x^i) := by
    rw [add_sub_cancel_right,mul_pow,gamma_ratio w,expo,lin,sq]
    rw [show (w^2-(d*x+w)^2)/50 = -w*d/25*x + -d*d/25*x^2/2 by ring]
    ring
  simp_rw [hh] at ht
  rw [term,← ht,intervalIntegral.integral_const_mul,scale,gamma_ratio z w]
  have hz := AppendixD.Force.gamma_pos z
  field_simp
  ring

theorem term_bound {z w d : ℝ} (h : Rec (lin w d) (sq d) c n)
    (hr : 0 ≤ r) (he : Allow (lin w d) (sq d) c n r) (i : ℕ) :
    |term z w d i - scale z w d i*value c n i| ≤ |scale z w d i| * (r/((n:ℝ)+i+2)) := by
  rw [normalize,←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (eval_bound h hr he i) (abs_nonneg _)

theorem assemble (z w d : ℝ) (i : ℕ) :
    moments z w d i = shift (term z w d) (z-w) 1 i := by
  let f (j : ℕ) (x : ℝ) := (i.choose j:ℝ)*((x-w)^j*γ x)*(-(z-w))^(i-j)
  have hi (j : ℕ) (_ : j ∈ Finset.range (i+1)) : IntervalIntegrable (f j) volume w (w+d) := by
    have := gammaCont
    exact Continuous.intervalIntegrable (by unfold f;fun_prop) _ _
  have he (x : ℝ) : (x-z)^i*γ x = ∑ j ∈ Finset.range (i+1), f j x := by
    rw [show x-z=x-w+ -(z-w) by ring,add_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    ring
  unfold moments
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum hi,shift,one_pow,mul_one,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f term
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  ring

#print axioms term_bound
#print axioms assemble
end AppendixE.Series
