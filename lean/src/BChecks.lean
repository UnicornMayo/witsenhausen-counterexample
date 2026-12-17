import BTrial
import AElement

/-! Exact rational endpoint checks. To bound exp(x) from above it suffices
to lower bound exp(−x/8) by a cubic and raise to the eighth power.
Squaring the resulting inequality removes each square root. -/
noncomputable section
namespace AppendixB.Trial
open Real
set_option maxHeartbeats 1800000

def P (x : ℝ) := 1 + (-x/8) + (-x/8)^2/2 + (-x/8)^3/6

theorem exp_lower {x : ℝ} (hp : 0 ≤ P x) : P x^8 ≤ exp (-x) := by
  have h := pow_le_pow_left₀ hp (AppendixA.exp_three (-x/8)) 8
  rw [← Real.exp_nat_mul, show (↑(8:ℕ):ℝ)*(-x/8) = -x by norm_num; ring] at h
  exact h

theorem quot_le {x S B : ℝ} (hs : 0 < S) (hb : 0 ≤ B) (hp : 0 ≤ P x)
    (h : 1 ≤ (B*P x^8)^2*S) : exp x / √S ≤ B := by
  have hq : 1 ≤ B*P x^8*√S := by
    have ha : 0 ≤ B*P x^8*√S := by positivity
    have hz : 1 ≤ (B*P x^8*√S)^2 := by rwa [mul_pow,sq_sqrt hs.le]
    nlinarith
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_lower hp) hb) (sqrt_nonneg S)
  rw [exp_neg] at he
  rw [div_le_iff₀ (by positivity)]
  have ha := hq.trans he
  field_simp at ha
  linarith only [ha]

theorem rt_le {q v : ℝ} (hq : 0 < q) (h : v^2*q ≤ 1) : v ≤ 1/√q := by
  rw [le_div_iff₀ (by positivity)]
  have hz : (v*√q)^2 ≤ 1 := by rwa [mul_pow,sq_sqrt hq.le]
  nlinarith

theorem block_upper {a c q u r v α x A B C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h₁ : entry q u r v 1 1 0 α x ≤ A) (h₂ : entry q u r v 1 0 0 α x ≤ B)
    (h₃ : entry q u r v (-1) 0 5 α x ≤ C) :
    block a c q u r v α x ≤ A+a*B+c*C :=
  add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ha))
    (mul_le_mul_of_nonneg_left h₃ hc)

theorem block_upper_equal {q u r v α x A B : ℝ}
    (h₁ : entry q u r v 1 1 0 α x ≤ A) (h₂ : entry q u r v 1 0 0 α x ≤ B) :
    block 1 0 q u r v α x ≤ A+B := by
  rw [block,one_mul,zero_mul,add_zero]
  exact add_le_add h₁ h₂

theorem check {q u r v p a c α x M Q R D E F : ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ M) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hq : Q ≤ 1/√q) (hr : R ≤ 1/√r)
    (hd : block a c q u q u α x ≤ D) (he : block a c q u r v α x ≤ E)
    (hf : block a c r v r v α x ≤ F)
    (hn : p^2 * D + 2*p * E + F ≤ M*(p*Q+R)^2) :
    form a c ⟨q,u,r,v,p⟩ α x ≤ M*mass ⟨q,u,r,v,p⟩ ^2 :=
  (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hd (sq_nonneg p))
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*p))) hf).trans
    (hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add (mul_le_mul_of_nonneg_left hq hp) hr) _) hm))
#print axioms quot_le
end AppendixB.Trial
