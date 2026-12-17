import ETrace

/-! Residual calculus for a scalar and its polynomial approximation.
All residuals here are real inequalities, with no floating-point
assumptions. In a product the first factor's error is multiplied by
the full second norm and the second error by the first polynomial
norm only. -/
noncomputable section
namespace AppendixE.Fit.Ball
open Real Set
set_option maxHeartbeats 2500000
set_option maxRecDepth 6800

def Close (a p r : ℝ) := |a-p| ≤ r

namespace Close
variable {a b p q r s k m n t v : ℝ}

theorem refl (a : ℝ) : Close a a 0 := by simp [Close]
theorem nonneg (ha : Close a p r) : 0 ≤ r := (abs_nonneg _).trans ha
theorem symm (ha : Close a p r) : Close p a r := by unfold Close;rw [abs_sub_comm];exact ha
theorem mono (ha : Close a p r) (hr : r ≤ s) : Close a p s := le_trans ha hr
theorem lower (ha : Close a p r) : p-r ≤ a := by linarith only [(abs_le.mp ha).1]
theorem upper (ha : Close a p r) : a ≤ p+r := by linarith only [(abs_le.mp ha).2]
theorem bound (ha : Close a p r) (hp : |p| ≤ m) : |a| ≤ m+r := by
  simpa only [sub_add_cancel,add_comm r] using
    (abs_add_le (a-p) p).trans (add_le_add ha hp)
theorem trans (ha : Close a p r) (hb : Close p q s) : Close a q (r+s) := by
  simpa only [Close,sub_add_sub_cancel] using
    (abs_add_le (a-p) (p-q)).trans (add_le_add ha hb)
theorem add (ha : Close a p r) (hb : Close b q s) : Close (a+b) (p+q) (r+s) := by
  unfold Close;rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)
theorem neg (ha : Close a p r) : Close (-a) (-p) r := by
  unfold Close;rw [neg_sub_neg];exact ha.symm
theorem sub (ha : Close a p r) (hb : Close b q s) : Close (a-b) (p-q) (r+s) :=
  ha.add hb.neg
theorem scale (ha : Close a p r) (k : ℝ) : Close (k*a) (k*p) (|k| * r) := by
  unfold Close;rw [←mul_sub,abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
theorem mul (ha : Close a p r) (hb : Close b q s) (hp : |p| ≤ m) (hB : |b| ≤ n) :
    Close (a*b) (p*q) (r*n+s*m) := by
  unfold Close
  rw [show a*b-p*q=(a-p)*b+(b-q)*p by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hB (abs_nonneg _) ha.nonneg)
    (mul_le_mul hb hp (abs_nonneg _) hb.nonneg)

theorem product (ha : Close a p r) (hb : Close b q s) (hp : |p| ≤ m) (hB : |b| ≤ n)
    (ht : Close (p*q) v t) : Close (a*b) v (r*n+s*m+t) :=
  (ha.mul hb hp hB).trans ht

theorem product_of_norms (ha : Close a p r) (hb : Close b q s) (hp : |p| ≤ m) (hq : |q| ≤ n)
    (ht : Close (p*q) v t) : Close (a*b) v (r*(n+s)+s*m+t) :=
  ha.product hb hp (hb.bound hq) ht

theorem sum {ι : Type} (I : Finset ι) {f g h : ι → ℝ} (hs : ∀ i ∈ I, Close (f i) (g i) (h i)) :
    Close (∑ i ∈ I, f i) (∑ i ∈ I, g i) (∑ i ∈ I, h i) := by
  unfold Close;rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hs)

theorem residual (h : Close 1 (a*q) r) (hr : r < 1) : 0 < a*q :=
  (sub_pos.mpr hr).trans_le h.symm.lower

theorem pos (h : Close 1 (a*q) r) (hr : r < 1) (hq : 0 < q) : 0 < a :=
  pos_of_mul_pos_left (h.residual hr) hq.le

theorem positive (h : Close 1 (a*q) r) (hr : r < 1) (hq : 0 < q)
    (hn : |q| ≤ n) : (1-r)/n ≤ a := by
  rw [abs_of_pos hq] at hn
  rw [div_le_iff₀ (hq.trans_le hn)]
  exact h.symm.lower.trans (mul_le_mul_of_nonneg_left hn (h.pos hr hq).le)

theorem inv (h : Close 1 (a*q) r) (hr : r < 1) (hn : |q| ≤ n) :
    Close a⁻¹ q (r*n/(1-r)) := by
  have hp := h.residual hr
  have h₀ : a ≠ 0 := left_ne_zero_of_mul hp.ne'
  rw [Close,le_div_iff₀ (sub_pos.mpr hr)]
  apply (mul_le_mul_of_nonneg_left h.symm.lower (abs_nonneg _)).trans
  rw [←abs_of_pos hp,←abs_mul,show (a⁻¹-q)*(a*q)=(1-a*q)*q by field_simp,abs_mul]
  exact mul_le_mul h hn (abs_nonneg _) h.nonneg

theorem log (h : Close 1 (a*exp (-q)) r) (hr : r < 1) :
    Close (Real.log a) q (r/(1-r)) := by
  let u := a*exp (-q)
  have hu : 0 < u := h.residual hr
  have ha := h.pos hr (exp_pos _)
  have ht : Real.log u=Real.log a-q := by
    unfold u; rw [Real.log_mul ha.ne' (exp_pos _).ne',log_exp];ring
  have hl : 1-r ≤ u := h.symm.lower
  have hh : u ≤ 1+r := h.symm.upper
  rw [Close,←ht,abs_le]
  constructor
  · rw [neg_le]
    have hv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at hv
    apply hv.trans
    rw [sub_le_iff_le_add,show r/(1-r)+1=1/(1-r) by
      have := sub_pos.mpr hr;field_simp;ring,←one_div]
    exact one_div_le_one_div_of_le (sub_pos.mpr hr) hl
  apply (Real.log_le_sub_one_of_pos hu).trans
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  linarith only [mul_le_mul_of_nonneg_right hh (sub_pos.mpr hr).le,sq_nonneg r]

theorem sqrt (h : Close a (q^2) r) (hm : 0 < m) (hq : m ≤ q) (hr : r < m^2) :
    Close (√a) q (r/(m+√(m^2-r))) := by
  have hv : m^2-r ≤ a := (sub_le_sub_right (pow_le_pow_left₀ hm.le hq 2) r).trans h.lower
  have ha := (sub_pos.mpr hr).trans_le hv
  rw [Close,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left
    ((add_le_add hq (Real.sqrt_le_sqrt hv)).trans_eq (add_comm _ _)) (abs_nonneg _)).trans
  rw [←abs_of_pos (show 0 < √a+q by have := hm.trans_le hq;positivity),
    ←abs_mul,mul_comm (√a-q),←sq_sub_sq,Real.sq_sqrt ha.le]
  exact h

#print axioms product
#print axioms inv
#print axioms log
#print axioms sqrt
end Close
end AppendixE.Fit.Ball
