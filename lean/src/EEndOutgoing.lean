import EEndOutgoingPair
import EEndIncoming
import EEndIncomingRange
import EEndOdds

/-! An outgoing edge cap at the smallest permitted spacing controls
all three terms at every larger spacing, including the polynomial
factors in the slope coefficients. -/
noncomputable section
namespace AppendixE.End.Heat.Out
open MeasureTheory Real Set AppendixA AppendixE.End.Ref.Overlap
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {d m L h c : ℝ}

theorem absorb (hm : 6.50 ≤ m) (hd : m ≤ d) :
    d^4 ≤ m^4*exp ((d^2-m^2)/8) := by
  have hm' : 0 ≤ m := by linarith
  have hs := mul_nonneg (show 0 ≤ m^2-16 by linarith [pow_le_pow_left₀ (by norm_num) hm 2])
    (sub_nonneg.mpr (pow_le_pow_left₀ hm' hd 2))
  have h₁ : d^2 ≤ m^2*exp ((d^2-m^2)/16) := by
    linarith only [hs,mul_le_mul_of_nonneg_left (add_one_le_exp ((d^2-m^2)/16)) (sq_nonneg m)]
  have h₂ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
  rw [mul_pow,←exp_nat_mul,show ↑(2:ℕ)*((d^2-m^2)/16)=(d^2-m^2)/8 by norm_num;ring] at h₂
  linarith only [h₂]

theorem weighted (hm : 6.50 ≤ m) (hd : m ≤ d)
    (hh : 0 ≤ h) (hu : h^2 ≤ 0.5) (hl : h*d ≤ L)
    (hc : 1.254*exp (-m^2/8-h*m/2-h^2/2) ≤ c) :
    d^4*(d*∫ y, w d L y) ≤ m^4*c := by
  have hp : 0 < d := by linarith
  have h₁ := kernel_upper hp (pow_le_pow_left₀ hh ((le_div_iff₀ hp).mpr hl) 2) hu
  have h₂ : d*(∫ y, w d L y) ≤ 1.254*exp (-d^2/8-L/2-h^2/2) := by
    have he := mul_le_mul_of_nonneg_left h₁ hp.le
    rw [←mul_assoc,←mul_assoc,mul_div_cancel₀ _ hp.ne'] at he
    exact he.trans (mul_le_mul_of_nonneg_right Upper.constant_le (exp_pos _).le)
  have h₃ := mul_le_mul (absorb hm hd) h₂
    (mul_nonneg hp.le (integral_nonneg (fun _ => (wpos _ _ _).le))) (by positivity)
  rw [mul_mul_mul_comm _ _ 1.254,←exp_add,mul_assoc] at h₃
  have h₄ : (d^2-m^2)/8+(-d^2/8-L/2-h^2/2) ≤ -m^2/8-h*m/2-h^2/2 :=
    by linarith only [hl,mul_le_mul_of_nonneg_left hd hh]
  exact h₃.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₄) (by norm_num : (0:ℝ) ≤ 1.254)).trans hc)
    (by positivity))

theorem charges (hm : 6.50 ≤ m) (hd : m ≤ d) (hd' : d ≤ 8.02)
    (hl : 0 ≤ L) (hc : d^4*(d*∫ y, w d L y) ≤ m^4*c) :
    d*(∫ y, (d-y)*w d L y) ≤ m*c/2 ∧
    alpha d L ≤ 0.126*m^3*c/2 ∧ beta d L ≤ 0.076*m^4*c/6 := by
  have hp : 0 < d := by linarith
  have hp' : 0 < m := by linarith
  have hi : Integrable (fun y => (d-y)*w d L y) volume := by
    convert int_poly d L d (-1) 0 0 0 using 1
    funext y;unfold Free.quartic;ring
  have h₁ := estimate hp hl hi (m:=d/2) (p:=fun x => d-x)
    (fun x hx => ⟨by linarith,by linarith⟩)
  have h₂ := estimate hp hl (int₂ d L) (p:=p₂ d) (two (by linarith) hd')
  have h₃ := estimate hp hl (int₃ d L) (p:=p₃ d) (three (by linarith) hd')
  have ht : 0 ≤ d*(∫ y, w d L y) := mul_nonneg hp.le (integral_nonneg (fun _ => (wpos _ _ _).le))
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < m^3 by positivity)
    linarith only [hc,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp'.le hd 3)
      (mul_nonneg hp.le ht),mul_le_mul_of_nonneg_left h₁ (show 0 ≤ d*m^3 by positivity)]
  · unfold alpha
    apply le_of_mul_le_mul_left _ hp'
    linarith only [hc,mul_le_mul_of_nonneg_right hd (mul_nonneg (pow_nonneg hp.le 3) ht),
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp.le hp'.le)]
  unfold beta
  linarith only [hc,mul_le_mul_of_nonneg_left h₃ hp.le]

theorem central {d L : ℝ} (hd : 6.50 ≤ d) (hd' : d ≤ 8.02) (hl : 0 ≤ L) :
    alpha d L ≤ 0.48 ∧ beta d L ≤ 0.48 := by
  have he : exp (-(6.50:ℝ)^2/8/2) ≤ 0.072 := by
    apply Finish.exp_upper <;> norm_num [Finish.trial]
  have he' := pow_le_pow_left₀ (exp_pos _).le he 2
  rw [←exp_nat_mul] at he'
  norm_num at he'
  have hc := weighted (L:=L) le_rfl hd (by norm_num : (0:ℝ) ≤ 0) (by norm_num)
    (by linarith) (c:=0.0066) (by norm_num;linarith only [he'])
  obtain ⟨_,hs,ht⟩ := charges le_rfl hd hd' hl hc
  exact ⟨by linarith only [hs],by linarith only [ht]⟩

theorem far (hd : 7.287 ≤ d) (hd' : d ≤ 8.02) (hl : 0.69*d ≤ L) :
    d*(∫ y, (d-y)*w d L y) ≤ 0.00041 ∧
    alpha d L ≤ 0.0027 ∧ beta d L ≤ 0.0038 := by
  have he : exp ((-(7.287:ℝ)^2/8-0.69*7.287/2-0.69^2/2)/2) ≤ 0.00915 := by
    apply Finish.exp_upper <;> norm_num [Finish.trial]
  have he' := pow_le_pow_left₀ (exp_pos _).le he 2
  rw [←exp_nat_mul] at he'
  norm_num at he'
  have hc := weighted (by norm_num) hd (by norm_num : (0:ℝ) ≤ 0.69) (by norm_num)
    hl (c:=0.000105) (by norm_num;linarith only [he'])
  obtain ⟨hr,hs,ht⟩ := charges (by norm_num) hd hd' (by linarith) hc
  exact ⟨by linarith only [hr],by linarith only [hs],by linarith only [ht]⟩

#print axioms far
end AppendixE.End.Heat.Out

namespace AppendixE.End.Ref
open Set

theorem nominal_upper {z : ℝ} (hz : |z| ≤ 26) :
    alpha z ≤ 0.48 ∧ beta z ≤ 0.48 := by
  rcases lt_or_ge (L z) 0 with hl|hl
  · exact negative_log hz hl
  exact Heat.Out.central (by linarith [Log.low z]) (all_gaps hz) hl

theorem nominal_bounds {z : ℝ} (hz : |z| ≤ 26) :
    alpha z ∈ Icc (0:ℝ) 0.48 ∧ beta z ∈ Icc (0:ℝ) 0.48 :=
  ⟨⟨(nominal_signs hz).1,(nominal_upper hz).1⟩,⟨(nominal_signs hz).2,(nominal_upper hz).2⟩⟩

theorem far_prices {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    A z ≤ 0.00041 ∧ alpha z ≤ 0.0027 ∧ beta z ≤ 0.0038 :=
  Heat.Out.far (by linarith [(Late.d17 hl hu).1])
    (all_gaps (by rw [abs_of_nonneg (by linarith)];exact hu)) (Late.ratio17 hl hu)

#print axioms nominal_bounds
#print axioms far_prices
end AppendixE.End.Ref
