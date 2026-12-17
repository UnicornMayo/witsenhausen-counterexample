import DTilt
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace AppendixD
open Real AppendixA AppendixD.Tilt
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

theorem exp_ceiling {x a : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ P7 (-x/16))
    (h : 1 ≤ a * P7 (-x/16)^16) : exp x ≤ a := by
  have he := pow_le_pow_left₀ hp (lower (-x/16)) 16
  rw [← Real.exp_nat_mul,show (↑(16:ℕ):ℝ)*(-x/16) = -x by norm_num; ring,exp_neg] at he
  have hb := h.trans (mul_le_mul_of_nonneg_left he ha)
  rw [← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul] at hb
  exact hb

private theorem prefix_est {y B : ℝ}
    (h : exp (-22+((y+4.40)/5)^2/2) ≤ 0.019)
    (he : exp (-((y/5)^2)/2+((y+4.40)/5)^2/2) ≤ B) :
    exp (-22)/(phi ((y+4.40)/5)/5) ≤ 0.25 ∧ phi (y/5)/phi ((y+4.40)/5) ≤ B := by
  have hu : √(2*π) ≤ 2.51 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d4]⟩
  unfold phi
  rw [exp_add,show ((y+4.40)/5)^2/2 = -(-(((y+4.40)/5)^2)/2) by ring,
    exp_neg (-(((y+4.40)/5)^2)/2),← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h he
  have hv := exp_pos (-(((y+4.40)/5)^2)/2)
  generalize exp (-(((y+4.40)/5)^2)/2) = v at h he hv ⊢
  generalize exp (-(y/5)^2/2) = w at he ⊢
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left hu (exp_pos (-22)).le,h,hv]
  field_simp
  linarith only [he]

theorem prefix_exp {y : ℝ} (h : y = 7.50 ∨ y = 25.22) :
    exp (-22)/(phi ((y+4.40)/5)/5) ≤ 0.25 ∧
    phi (y/5)/phi ((y+4.40)/5) ≤ if y = 7.50 then 5.52 else 125 := by
  rcases h with rfl|rfl <;> apply prefix_est <;>
    apply exp_ceiling <;> norm_num [P7]

theorem tail_exp : exp (-2.38*4.311/5) ≤ 0.129 ∧ exp (-5.924*4.311/5) ≤ 0.0061 := by
  constructor <;> apply exp_ceiling <;> norm_num [P7]

private theorem trig : π*phi 0/sin (π*(3/8)) ≤ 1.357 := by
  let x := π*(3/8)
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi (by unfold x; positivity)
    (by unfold x; linarith [pi_pos])
  have hc := cos_two_mul_eq_one_sub x
  rw [show 2*x = π-π/4 by unfold x; ring,cos_pi_sub,cos_pi_div_four] at hc
  have hq : (1.414:ℝ) ≤ √2 := le_sqrt (by norm_num) (by norm_num) |>.mpr (by norm_num)
  have hb : 0.8535 ≤ sin x ^ 2 := by linarith
  have he : phi 0 = 1 / √(2*π) := by simp [phi]
  rw [he,div_le_iff₀ hs]
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb pi_pos.le,
    mul_lt_mul_of_pos_right pi_lt_d4 pi_pos,pi_pos]

theorem factor_exp :
    π*8.20*phi 0/sin (π*(3/8))*exp (-(3/8)*(5/8)*8.20^2/2) ≤ 0.004211 := by
  have hc : π*8.20*phi 0/sin (π*(3/8)) ≤ 8.20*1.357 := by
    rw [show π*8.20*phi 0 = 8.20*(π*phi 0) by ring,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left trig (by norm_num)
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 8.20*1.357)]
  apply exp_ceiling <;> norm_num [P7]

private theorem interaction {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a)
    (h : 0.004211^8*x^3 < a^8) : 0.004211*x^(3/8:ℝ) < a := by
  by_contra! hn
  have hb := pow_le_pow_left₀ ha.le hn 8
  rw [mul_pow,← Real.rpow_mul_natCast hx,show (3/8:ℝ)*↑(8:ℕ) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast] at hb
  exact h.not_ge hb

theorem interaction_exp : 0.004211*(110:ℝ)^(3/8:ℝ)<0.025 ∧
    0.004211*(9850:ℝ)^(3/8:ℝ)<0.1325 := by
  constructor <;> apply interaction <;> norm_num
#print axioms prefix_exp
#print axioms factor_exp
#print axioms interaction_exp
#print axioms tail_exp
end AppendixD
