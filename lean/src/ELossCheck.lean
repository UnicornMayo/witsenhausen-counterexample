import ELossCurve

noncomputable section
namespace AppendixE.Loss
open Real
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def cubic (x : ℝ) := 1+x/64+(x/64)^2/2+(x/64)^3/6
def upper (x : ℝ) := (cubic x ^ 64)⁻¹

theorem exp_upper {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ upper x := by
  have hh : 0 < cubic x := by unfold cubic;positivity
  have hu := pow_le_pow_left₀ hh.le (AppendixA.exp_three (x/64)) 64
  rw [← exp_nat_mul,show (↑(64:ℕ):ℝ)*(x/64)=x by norm_num;ring] at hu
  rw [Real.exp_neg]
  exact (inv_le_inv₀ (exp_pos _) (pow_pos hh 64)).mpr hu

def test (d A B C x : ℝ) :=
  0.31333*d*(A*upper (d^2/8+(x/d)^2/2)+B*upper ((d/2+x/d)^2/2)+C*upper ((-d/2+x/d)^2/2))

theorem scaled_test {d A B C x : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) :
    scaled d A B C x ≤ test d A B C x := by
  unfold scaled curve test bell
  rw [zero_add,mul_assoc A,← Real.exp_add,show -(d^2)/8+ -((x/d)^2)/2= -(d^2/8+(x/d)^2/2) by ring,
    neg_div,neg_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (exp_upper (by positivity)) ha)
    (mul_le_mul_of_nonneg_left (exp_upper (by positivity)) hb))
    (mul_le_mul_of_nonneg_left (exp_upper (by positivity)) hc)

theorem test_endpoint {a b d A B C x v : ℝ} (hx : x ∈ Set.Icc a b)
    (hd : 0 < d) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hu : A^2 ≤ 36*B*C) (h₁ : 2 ≤ d/2+a/d) (h₂ : 2 ≤ d/2-b/d)
    (hl : test d A B C a ≤ v) (hr : test d A B C b ≤ v) :
    raw d A B C x ≤ v :=
  endpoint hd ha hb hc hu h₁ h₂ hx ((scaled_test hd.le ha hb hc).trans hl)
    ((scaled_test hd.le ha hb hc).trans hr)

#print axioms test_endpoint
end AppendixE.Loss
