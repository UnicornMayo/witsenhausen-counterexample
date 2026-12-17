import ESpaceLogistic

/-! A global lower integral with a compactly supported positive-side
test. The term linear in log odds integrates to zero by symmetry. -/
noncomputable section
namespace AppendixE.Space
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 1800000

abbrev window := Icc (-4:ℝ) 4

theorem tail_K :
    π/8-4/3*exp (-6) ≤ ∫ t in window, K t^3 := by
  let p := fun t : ℝ => (Ioi (4:ℝ)).indicator (fun t => exp ((-3/2)*t)) t
  have hp : (∫ t, p |t|) = 4/3*exp (-6) := by
    rw [integral_comp_abs]
    unfold p
    rw [setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right (by norm_num),
      integral_exp_mul_Ioi (by norm_num)]
    ring_nf
  have hi : Integrable (fun t => p |t|) volume := by
    by_contra h
    rw [integral_undef h] at hp
    exact (show 0 < 4/3*exp (-6) by positivity).ne hp
  have hj : (∫ t in windowᶜ, K t^3) ≤ ∫ t, p |t| := by
    rw [← integral_indicator (measurableSet_Icc.compl : MeasurableSet windowᶜ)]
    apply integral_mono (K3_int.indicator measurableSet_Icc.compl) hi
    intro t
    by_cases h : t ∈ windowᶜ
    · rw [indicator_of_mem h]
      have hv : 4 < |t| := lt_of_not_ge fun hv => h (abs_le.mp hv)
      change _ ≤ p |t|
      unfold p
      rw [indicator_of_mem (show |t| ∈ Ioi (4:ℝ) from hv),← K_abs, K,
        show (-3/2)*|t|=(↑(3:ℕ))*(-|t|/2) by norm_num; ring,exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) (by nlinarith [sq_nonneg (exp (-|t|/2))])) _
    rw [indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hc := integral_add_compl (measurableSet_Icc : MeasurableSet window) K3_int
  linarith only [hc,hp,hj,K_third]

def poly (d L t : ℝ) := (1 - (t^2+2*L*t)/(2*d^2))*K t^3
def factor (d : ℝ) := π/8-(4-π)/(2*d^2)-4/3*exp (-6)
def test (d L A B t : ℝ) := A * window.indicator (poly d L) t - B*K t

theorem poly_int (d L : ℝ) : IntegrableOn (poly d L) window := by
  have hc := K_cont
  have ht : Continuous (poly d L) := by unfold poly; fun_prop
  exact ht.integrableOn_Icc

theorem test_int (d L A B : ℝ) : Integrable (test d L A B) volume :=
  (((poly_int d L).integrable_indicator measurableSet_Icc).const_mul A).sub (K1_int.const_mul B)

theorem test_bound (d L A B : ℝ) (ha : 0 ≤ A) :
    A*factor d-B*π ≤ ∫ t, test d L A B t := by
  have hc := K_cont
  have hu : IntegrableOn (fun t => t*K t^3) window :=
    (show Continuous (fun t => t*K t^3) by fun_prop).integrableOn_Icc
  have ho : (∫ t in window, t*K t^3) = 0 := by
    have h := integral_neg_eq_self ((Icc (-4:ℝ) 4).indicator (fun t => t*K t^3)) volume
    have he (t : ℝ) : (Icc (-4:ℝ) 4).indicator (fun t => t*K t^3) (-t)
        = - ((Icc (-4:ℝ) 4).indicator (fun t => t*K t^3) t) := by
      have hh : -t ∈ Icc (-4:ℝ) 4 ↔ t ∈ Icc (-4:ℝ) 4 := by
        simp only [mem_Icc]; constructor <;> intro a <;> constructor <;> linarith [a.1,a.2]
      by_cases ht : t ∈ Icc (-4:ℝ) 4
      · rw [indicator_of_mem (hh.mpr ht),indicator_of_mem ht,K_neg,neg_mul]
      rw [indicator_of_notMem (mt hh.mp ht),indicator_of_notMem ht,neg_zero]
    simp_rw [he,integral_neg,integral_indicator measurableSet_Icc] at h
    unfold window
    linarith
  have hm : (∫ t in window, t^2*K t^3) ≤ 4-π :=
    (setIntegral_le_integral K_moment_bound.1 (Eventually.of_forall
      fun t => mul_nonneg (sq_nonneg t) (pow_nonneg (K_pos t).le _))).trans K_moment_bound.2
  unfold test
  rw [integral_sub (((poly_int d L).integrable_indicator measurableSet_Icc).const_mul _)
    (K1_int.const_mul _),integral_const_mul, integral_const_mul,integral_indicator measurableSet_Icc,
    K_first]
  gcongr
  have hp : poly d L = fun t => K t^3-(t^2*K t^3+2*L*(t*K t^3))/(2*d^2) := by
    ext t; unfold poly; ring
  have htmp : IntegrableOn (fun t => (t^2*K t^3+2*L*(t*K t^3))/(2*d^2)) window :=
    ((K_moment_bound.1.restrict.add (hu.const_mul (2*L))).div_const _)
  rw [hp,integral_sub K3_int.restrict htmp,integral_div,
    integral_add K_moment_bound.1.restrict (hu.const_mul _),integral_const_mul,ho,mul_zero,add_zero]
  unfold factor
  linarith only [tail_K,div_le_div_of_nonneg_right hm (show 0 ≤ 2*d^2 by positivity)]

#print axioms test_bound
end AppendixE.Space
