import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Sharp logistic moments needed in the translation inequality. -/
noncomputable section
namespace AppendixE.Space
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 2200000

def K (t : ℝ) := exp (-t/2)/(1+(exp (-t/2))^2)

theorem K_pos (t : ℝ) : 0 < K t := by unfold K; positivity

theorem K_neg (t : ℝ) : K (-t) = K t := by
  unfold K
  rw [neg_neg,neg_div,exp_neg]
  field_simp
  ring

theorem K_abs (t : ℝ) : K |t| = K t := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,K_neg]

theorem K_cont : Continuous K := by
  unfold K
  fun_prop (disch := intro; positivity)

theorem K_cos (t : ℝ) : 2*cosh (t/2)*K t = 1 := by
  rw [K,cosh_eq,neg_div,exp_neg]
  field_simp

theorem K_moment (t : ℝ) : t^2*K t^3 ≤ 4*K t^2-8*K t^3 := by
  have hb : (t/4)^2 ≤ sinh (t/4)^2 := by
    rcases le_total 0 (t/4) with ht|ht
    · exact pow_le_pow_left₀ ht (self_le_sinh_iff.mpr ht) 2
    simpa only [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr ht)
      (neg_le_neg (sinh_le_self_iff.mpr ht)) 2
  have hc : t^2 ≤ 8*(cosh (t/2)-1) := by
    rw [show t/2 = 2*(t/4) by ring,cosh_two_mul,cosh_sq]
    linarith only [hb]
  have hp := K_pos t
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ K t^3),
    congrArg (fun x => x*(K t)^2) (K_cos t)]

theorem K_integral {f : ℝ → ℝ} {n : ℕ} (hf : ContinuousAt f 0)
    (hz : f 0 = 0)
    (hd : ∀ v, HasDerivAt f (-2*v^n/(1+v^2)^(n+1)) v) :
    (∫ t, K t^(n+1)) = -2*f 1 := by
  let u := fun t : ℝ => exp (-t/2)
  have hu (t) : HasDerivAt u (-u t/2) t := by
    exact (((hasDerivAt_id' t).neg.div_const 2).exp).congr_deriv (by simp only [u, Pi.neg_apply]; ring)
  have he (t) : HasDerivAt (f ∘ u) (K t^(n+1)) t :=
    ((hd (u t)).comp t (hu t)).congr_deriv (by
      change _ = (u t/(1+u t^2))^(n+1)
      rw [div_pow,pow_succ (u t)]
      ring)
  have hv : Tendsto u atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0:ℝ)<2))
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0)
    (fun t _ => he t) (fun t _ => pow_nonneg (K_pos t).le _) (hf.tendsto.comp hv)
  have hh := integral_comp_abs (f:=fun t => K t^(n+1))
  simp only [K_abs] at hh
  rw [hh,hi,hz]
  simp [u]

theorem K_first : (∫ t, K t) = π := by
  have hi := K_integral (n:=0) (f:=fun x => -2*arctan x) (by fun_prop) (by simp)
    (fun v => ((hasDerivAt_arctan v).const_mul (-2)).congr_deriv (by simp; ring))
  simpa [arctan_one] using hi.trans (show -2*(-2*arctan 1)=π by rw [arctan_one]; ring)

theorem K_second : (∫ t, K t^2) = 1 := by
  have hi := K_integral (n:=1) (f:=fun x => 1/(1+x^2)-1) (by fun_prop (disch := norm_num))
    (by norm_num) (fun v =>
      (((hasDerivAt_const v (1:ℝ)).div (((hasDerivAt_id' v).pow 2).const_add 1) (by norm_num; positivity)).sub_const 1).congr_deriv
        (by norm_num))
  exact hi.trans (by norm_num)

theorem K_third : (∫ t, K t^3) = π/8 := by
  let f := fun x : ℝ => -(arctan x - x*(1-x^2)/(1+x^2)^2)/4
  have hd (v : ℝ) : HasDerivAt f (-2*v^2/(1+v^2)^(2+1:ℕ)) v := by
    have h := (hasDerivAt_id' v).pow 2
    have he := ((hasDerivAt_id' v).mul (h.const_sub 1)).div
      ((h.const_add 1).pow 2) (by norm_num; positivity)
    exact (((hasDerivAt_arctan v).sub he).neg.div_const 4).congr_deriv (by
      norm_num
      field_simp
      ring)
  have hi := K_integral (n:=2) (f:=f) (hd _).continuousAt (by simp [f]) hd
  exact hi.trans (by norm_num [f,arctan_one]; ring)

theorem K1_int : Integrable K volume := by
  by_contra h
  exact pi_pos.ne' (K_first.symm.trans (integral_undef h))

theorem K2_int : Integrable (fun t => K t^2) volume := by
  by_contra h
  exact one_ne_zero (K_second.symm.trans (integral_undef h))

theorem K3_int : Integrable (fun t => K t^3) volume := by
  by_contra h
  exact (show 0 < π/8 by positivity).ne' (K_third.symm.trans (integral_undef h))

theorem K_moment_bound :
    Integrable (fun t => t^2*K t^3) volume ∧ (∫ t, t^2*K t^3) ≤ 4-π := by
  have hh : Integrable (fun t => 4*K t^2-8*K t^3) volume :=
    (K2_int.const_mul 4).sub (K3_int.const_mul 8)
  have hi : Integrable (fun t => t^2*K t^3) volume :=
    hh.mono_nonneg (by have := K_cont; fun_prop)
      (.of_forall fun t => mul_nonneg (sq_nonneg _) (pow_nonneg (K_pos t).le _))
      (.of_forall K_moment)
  refine ⟨hi,(integral_mono hi hh K_moment).trans_eq ?_⟩
  rw [integral_sub (K2_int.const_mul 4) (K3_int.const_mul 8),integral_const_mul,integral_const_mul,
    K_second,K_third]
  ring

#print axioms K_first
#print axioms K_third
#print axioms K_moment_bound
end AppendixE.Space
