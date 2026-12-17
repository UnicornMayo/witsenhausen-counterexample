import EFitShape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
namespace AppendixE.Fit.Pair
open Real AppendixA MeasureTheory Mixture
set_option maxHeartbeats 3400000
set_option maxRecDepth 8000

variable (P : Pair)

theorem Cpos : 0 < P.C := by
  simp only [C,coeff,mul_one]
  apply mul_pos P.pd
  have hp (x : ℝ) := mul_pos (phi_pos x) (P.rpos x)
  apply lt_of_le_of_ne (integral_nonneg fun x => (hp x).le)
  intro h
  obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg (fun x => (hp x).le)
    (P.times Tail.int_phi)).mp h.symm).exists
  exact (hp x).ne' hx

theorem Ccap : P.C * exp ((P.d/2)^2/2 + P.L/2) ≤ 1.254 := by
  let a := (P.d/2)^2/2+P.L/2
  have hz : P.scale*exp a=1 := by unfold scale a;rw [←exp_add];ring_nf;exact exp_zero
  have hn : π/√(2*π) ≤ 1.254 := by
    rw [div_le_iff₀ (by positivity)]
    have h : π^2 ≤ (1.254*√(2*π))^2 := by
      rw [mul_pow,sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right pi_lt_d4.le pi_pos.le]
    nlinarith [sqrt_nonneg (2*π)]
  let F := fun y => P.d*(phi y*P.r y)*exp a
  have hf : Bound F 1.254 := by
    have ht := P.rootlim
    refine ⟨_,_,_,ht.1.const_mul (2/√(2*π)),ht.2.const_mul _,?_,fun y => ?_⟩
    · exact le_trans (le_of_eq (by ring)) hn
    refine ⟨_,(P.droot' y).const_mul _,?_⟩
    have hk : K (P.psi y) = P.root y/(1+P.root y^2) := by
      rw [K,cosh_eq,exp_neg,←P.odds_exp]
      have hp := P.root_pos y
      field_simp
      ring
    have he : F y = P.d*K (P.psi y)*phi (y-P.d/2) := by
      unfold F
      rw [P.kernel_eq,show P.d*(P.scale*(K (P.psi y)*phi (y-P.d/2)))*exp a =
        (P.scale*exp a)*(P.d*K (P.psi y)*phi (y-P.d/2)) by ring,hz,one_mul]
    rw [he,←hk]
    have hq : phi (y-P.d/2) ≤ 1/√(2*π) :=
      div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y-P.d/2)])) (by positivity)
    exact (mul_le_mul_of_nonneg_left hq (mul_pos P.pd (Kpos _)).le).trans (le_of_eq (by ring))
  have hr : Continuous P.r := continuous_iff_continuousAt.mpr fun x => (P.dr x).continuousAt
  have he := (hf.apply (by unfold F phi;fun_prop) (fun y =>
    mul_nonneg (mul_pos P.pd (mul_pos (phi_pos _) (P.rpos _))).le (exp_pos _).le)).2
  unfold F at he
  rw [integral_mul_const,integral_const_mul] at he
  simpa only [C,coeff,mul_one] using he

#print axioms Ccap
end AppendixE.Fit.Pair

namespace AppendixE.Fit.Scalar
open Real Set
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000

theorem cosh4 (t : ℝ) : 1+t^2/2+t^4/24 ≤ cosh t := by
  have h := (hasSum_cosh t).summable.sum_le_tsum (Finset.range 3)
    (fun n _ => by rw [pow_mul];positivity)
  rw [(hasSum_cosh t).tsum_eq] at h
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact h

theorem E6 (x : ℝ) (hx : 0 ≤ x) :
    1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720 ≤ exp x := by
  have h := sum_le_exp_of_nonneg hx 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact h

def Rates (a₀ M k b n p : ℝ) : Prop :=
  1.254*k ≤ 2*b*exp (a₀^2/2) ∧ 1.254*n ≤ 0.03*exp (a₀^2/2-M/2) ∧
  1.254*p ≤ 0.03*exp (a₀^2/2)

private theorem at20 {t : ℝ} (ht : 0 ≤ t) :
    (∑ n ∈ Finset.range 20, t^n/(n.factorial:ℝ)) ≤ exp t := sum_le_exp_of_nonneg ht _

theorem low : Rates 2.9 4.5 0.85 0.008 0.16 1.55 := by
  have h := at20 (by norm_num : 0 ≤ (2.9:ℝ)^2/2)
  have hz := at20 (by norm_num : 0 ≤ (2.9:ℝ)^2/2-4.5/2)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h hz
  unfold Rates
  norm_num
  constructor
  · linarith
  constructor <;> linarith

theorem high : Rates 3.2 6.75 0.33 0.00125 0.135 3.9 := by
  have h := at20 (by norm_num : 0 ≤ (3.2:ℝ)^2/2)
  have hz := at20 (by norm_num : 0 ≤ (3.2:ℝ)^2/2-6.75/2)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h hz
  unfold Rates
  norm_num
  constructor
  · linarith
  constructor <;> linarith

end AppendixE.Fit.Scalar
