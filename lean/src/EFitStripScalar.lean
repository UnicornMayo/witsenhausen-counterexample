import EFitNormalize

/-! Tangency at the unrestricted maximum of a fourth power times a
Gaussian density ratio. -/
noncomputable section
namespace AppendixE.Fit.Band
open Real Set
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400

def Rate (a v : ℝ) := (0.036^2*a)^2*exp v ≤ 0.00033*3.8

theorem tangent {x t y v : ℝ} (hx : 0 ≤ x) (ht : 0 < t)
    (he : 4*(x/t-1)+y = v) (hv : Rate (t^2) v) : Rate (x^2) y := by
  have hh : x/t ≤ exp (x/t-1) := by linarith only [add_one_le_exp (x/t-1)]
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hx ht.le) hh 4)
    (exp_pos y).le
  rw [←exp_nat_mul,←exp_add,show (↑(4:ℕ):ℝ)=4 by norm_num,he] at hm
  apply le_trans _ hv
  have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ (0.036^2*t^2)^2 by positivity)
  exact le_trans (le_of_eq (by field_simp)) h

theorem upper {x u : ℝ} (n : ℕ) (hn : 0 ≤ (↑n:ℝ)-x)
    (hh : 2.719^n ≤ u*(1+((↑n:ℝ)-x)+((↑n:ℝ)-x)^2/2+((↑n:ℝ)-x)^3/6+
      ((↑n:ℝ)-x)^4/24+((↑n:ℝ)-x)^5/120+((↑n:ℝ)-x)^6/720))
    (hu : 0 ≤ u) : exp x ≤ u := by
  apply le_of_mul_le_mul_right _ (exp_pos ((↑n:ℝ)-x))
  rw [←exp_add,add_sub_cancel,show (↑n:ℝ)=(↑n:ℝ)*1 by ring,exp_nat_mul,mul_one]
  exact le_trans (pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) n)
    (hh.trans (mul_le_mul_of_nonneg_left (Scalar.E6 _ hn) hu))

theorem start {t v u : ℝ} (hh : exp v ≤ u) (hu : (0.036^2*t)^2*u ≤ 0.00033*3.8) :
    Rate t v := (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans hu

theorem positive {z : ℝ} (hz : 0 ≤ z) : Rate ((4.81+0.14*z)^2) (-1.9*z/25) := by
  apply tangent (t:=140/19) (v:=-19444/14000) (by positivity) (by norm_num)
  · ring
  apply start (u:=0.251)
  · apply upper 0 <;> norm_num
  norm_num

theorem inward {z : ℝ} (hz : z ≤ 26) : Rate ((3.6-0.08*z)^2) (3.6*z/25) := by
  apply tangent (t:=20/9) (v:=2.48) (by linarith) (by norm_num)
  · ring
  apply start (u:=21)
  · apply upper 3 <;> norm_num
  norm_num

theorem outward {z : ℝ} (hz : z ≤ 26) : Rate ((4.81-0.08*z)^2) (1.9*z/25) := by
  apply tangent (t:=80/19) (v:=0.5695) (by linarith) (by norm_num)
  · ring
  apply start (u:=2)
  · apply upper 1 <;> norm_num
  norm_num

theorem middle {z : ℝ} (hz : z ≤ 26) :
    Rate 4.56 (3.6*z/25+(1.9^2-3.6^2)/50) := by
  apply start (u:=35.5)
  · apply le_trans (b:=exp 3.557) (exp_le_exp.mpr (by linarith))
    apply upper 4 <;> norm_num
  norm_num

#print axioms positive
#print axioms inward
#print axioms outward
#print axioms middle
end AppendixE.Fit.Band
