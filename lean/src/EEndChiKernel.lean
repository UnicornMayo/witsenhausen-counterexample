import EEndUpperIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! A sharper overlap cap for moderately tilted binary edges. It needs
only a lower second moment and an upper fourth moment of the logistic
kernel. Both follow by comparison with elementary exponentials. -/
noncomputable section
namespace AppendixE.End.Heat.Chi
open MeasureTheory Real Filter Topology Set AppendixA AppendixE.End.Ref.Overlap
set_option maxHeartbeats 2200000
variable {a : ℝ}

theorem base (ha : 0 < a) :
    IntegrableOn (fun t => K (a*t)) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), K (a*t)) = π/(4*a) := by
  let F (t : ℝ) := arctan (exp (a*t))/a
  have d (t : ℝ) : HasDerivAt F (K (a*t)) t := by
    refine (((hasDerivAt_arctan _).comp t ((hasDerivAt_id' t).const_mul a).exp).div_const a).congr_deriv ?_
    unfold K
    field_simp
  have h₁ : Tendsto F atTop (𝓝 ((π/2)/a)) :=
    ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha))).div_const a
  have h₂ : (∫ t in Ioi (0:ℝ), K (a*t)) = π/(4*a) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0)
      (fun t _ => d t) (fun t _ => by unfold K;positivity) h₁]
    unfold F;rw [mul_zero,exp_zero,arctan_one];ring
  refine ⟨?_,h₂⟩
  by_contra hh
  rw [integral_undef hh] at h₂
  exact (show 0 < π/(4*a) by positivity).ne h₂

theorem moment₂ (ha : 0 < a) :
    IntegrableOn (fun t => t^2*exp (-(a*t))) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), t^2*exp (-(a*t))) = 2/a^3 := by
  have hh := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : 0 < (↑(2:ℕ):ℝ)+1) ha
  rw [Gamma_nat_eq_factorial,add_sub_cancel_right,show (↑(2:ℕ):ℝ)+1=↑(3:ℕ) by norm_num,
    rpow_natCast] at hh
  simp only [rpow_natCast] at hh
  have he : (∫ t in Ioi (0:ℝ), t^2*exp (-(a*t))) = 2/a^3 := by
    rw [hh]
    norm_num [Nat.factorial]
    ring
  refine ⟨?_,he⟩
  by_contra h
  rw [integral_undef h] at he
  exact (show 0 < 2/a^3 by positivity).ne he

theorem moment₄ (ha : 0 < a) :
    IntegrableOn (fun t => t^4*exp (-(a*t))) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), t^4*exp (-(a*t))) = 24/a^5 := by
  have hh := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : 0 < (↑(4:ℕ):ℝ)+1) ha
  rw [Gamma_nat_eq_factorial,add_sub_cancel_right,show (↑(4:ℕ):ℝ)+1=↑(5:ℕ) by norm_num,
    rpow_natCast] at hh
  simp only [rpow_natCast] at hh
  have he : (∫ t in Ioi (0:ℝ), t^4*exp (-(a*t))) = 24/a^5 := by
    rw [hh]
    norm_num [Nat.factorial]
    ring
  refine ⟨?_,he⟩
  by_contra h
  rw [integral_undef h] at he
  exact (show 0 < 24/a^5 by positivity).ne he

theorem squeeze (r : ℝ) : exp (-r)-exp (-(3*r)) ≤ K r ∧ K r ≤ exp (-r) := by
  rw [←K_even,K,show -(3*r)=(↑(3:ℕ):ℝ)*(-r) by norm_num,exp_nat_mul,
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨by linarith only [pow_nonneg (exp_pos (-r)).le 5],
    by linarith only [pow_nonneg (exp_pos (-r)).le 3]⟩

#print axioms base
#print axioms moment₂
#print axioms moment₄
end AppendixE.End.Heat.Chi
