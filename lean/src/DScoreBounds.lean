import DScore
import DTwoMills
import BWall

/-! The explicit D.5 Gaussian score norms and rounded cutoffs. -/
noncomputable section
namespace AppendixD.Switch
open Real Set MeasureTheory NormalTail
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

theorem ratio_bounds {x : ℝ} (hx : 0 < x) :
    x*(x^2+5)/(x^4+6*x^2+3) < ratio x ∧ ratio x < (x^2+2)/(x*(x^2+3)) := by
  obtain ⟨h,k⟩ := two_mills_strict hx
  unfold ratio
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (phi_pos _)]
    linarith only [h]
  rw [div_lt_div_iff₀ (phi_pos _) (by positivity)]
  linarith only [k]

theorem primitive_bound {u v : ℝ} (huv : u ≤ v) :
    115 * (∫ t in Ioc u v, 1/φ t) ≤ Score.P v / φ v - Score.P u / φ u := by
  let p := fun x : ℝ => (115+(4*x^2-14*x+11)^2)/φ x
  have hp : Continuous p :=
    (by fun_prop : Continuous (fun x : ℝ => 115+(4*x^2-14*x+11)^2)).div
      phi_cont (fun x => (phi_pos x).ne')
  have he : (∫ t in u..v, p t) = Score.P v / φ v - Score.P u / φ u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => Score.primitive (phi_deriv x) (phi_pos x)) (hp.intervalIntegrable u v)
  rw [← he,intervalIntegral.integral_of_le huv,← integral_const_mul]
  apply integral_mono ((reciprocal_int u v).const_mul 115)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp (hp.intervalIntegrable u v))
  intro x
  unfold p
  change 115*(1/φ x) ≤ _
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (phi_pos _).le

theorem inv_phi (x y : ℝ) : y / φ x = √(2*π) * (y*exp (x^2/2)) := by
  unfold φ c
  rw [show π/(1/2) = 2*π by ring,show -(1/2:ℝ)*x^2 = -(x^2/2) by ring,exp_neg]
  have hp : 0 < √(2*π) := by positivity
  field_simp

theorem norm_upper {u v l h : ℝ} (hu : 0 ≤ u) (hv : u < v)
    (hu' : 0 ≤ Score.P u) (hv' : 0 ≤ Score.P v)
    (hl : l ≤ exp (u^2/2)) (hh : exp (v^2/2) ≤ h) :
    normSq u v ≤ 2.507*((Score.P v*h-Score.P u*l)/115+
      (v^2+2)/(v*(v^2+3))*h) := by
  have hp := primitive_bound hv.le
  rw [inv_phi v,inv_phi u] at hp
  have hr := mul_le_mul (ratio_bounds (hu.trans_lt hv)).2.le hh
    (exp_pos _).le (by have hv0 := hu.trans_lt hv; positivity)
  have h1 := mul_le_mul_of_nonneg_left hl hu'
  have h2 := mul_le_mul_of_nonneg_left hh hv'
  have hn : normSq u v ≤ √(2*π)*((Score.P v*h-Score.P u*l)/115+
      (v^2+2)/(v*(v^2+3))*h) := by
    unfold normSq
    rw [inv_phi v]
    linarith only [hp,mul_le_mul_of_nonneg_left h1 (sqrt_nonneg (2*π)),
      mul_le_mul_of_nonneg_left h2 (sqrt_nonneg (2*π)),
      mul_le_mul_of_nonneg_left hr (sqrt_nonneg (2*π))]
  have hs : √(2*π) ≤ 2.507 := by
    rw [sqrt_le_iff]
    constructor
    · norm_num
    · linarith only [pi_lt_d4]
  exact hn.trans (mul_le_mul_of_nonneg_right hs
    (nonneg_of_mul_nonneg_right ((norm_pos hv).le.trans hn) (by positivity)))

open AppendixA.Finish

private theorem phi1lo : 1.215 ≤ exp (((5:ℝ)/8)^2/2) := by
  exact (AppendixB.bracket (x := -(((5:ℝ)/8)^2/2)) (a:=1.215) (b:=1.216)
    (by norm_num [trial]) (by norm_num [trial]) (by norm_num)
    (by norm_num [trial]) (by norm_num [trial])).1.trans (by rw [neg_neg])

private theorem phi1hi : exp ((2:ℝ)^2/2) ≤ 7.390 := by
  apply exp_upper <;> norm_num [trial]

private theorem phi2lo : 4.623 ≤ exp (((7:ℝ)/4)^2/2) := by
  exact (AppendixB.bracket (x := -(((7:ℝ)/4)^2/2)) (a:=4.623) (b:=4.624)
    (by norm_num [trial]) (by norm_num [trial]) (by norm_num)
    (by norm_num [trial]) (by norm_num [trial])).1.trans (by rw [neg_neg])

private theorem phi2hi : exp (((8:ℝ)/3)^2/2) ≤ 35.008 := by
  have he : exp ((8:ℝ)/9) ≤ 2.43243 := by apply exp_upper <;> norm_num [trial]
  have h := pow_le_pow_left₀ (exp_pos _).le he 4
  rw [← exp_nat_mul, show (↑(4:ℕ):ℝ)*(8/9) = (8/3)^2/2 by norm_num] at h
  exact h.trans (by norm_num)

theorem score_first : 2.418 < cutoff 2 ∧ normSq (5/8) 2 < 18.27 ∧ normSq (5/8) 2 ≤ 4.29^2 := by
  have h := norm_upper (by norm_num) (by norm_num) (by norm_num [Score.P])
    (by norm_num [Score.P]) phi1lo phi1hi
  have he : normSq (5/8) 2 < 18.27 := h.trans_lt (by norm_num [Score.P])
  refine ⟨?_,he,by linarith⟩
  unfold cutoff
  linarith only [(ratio_bounds (by norm_num : (0:ℝ)<2)).1]

theorem score_second : 3 < cutoff (8/3) ∧ normSq (7/4) (8/3) < 62.34 ∧
    normSq (7/4) (8/3) ≤ 7.90^2 := by
  have h := norm_upper (by norm_num) (by norm_num) (by norm_num [Score.P])
    (by norm_num [Score.P]) phi2lo phi2hi
  have he : normSq (7/4) (8/3) < 62.34 := h.trans_lt (by norm_num [Score.P])
  refine ⟨?_,he,by linarith⟩
  unfold cutoff
  linarith only [(ratio_bounds (by norm_num : (0:ℝ)<8/3)).1]

#print axioms score_first
#print axioms score_second
end AppendixD.Switch
