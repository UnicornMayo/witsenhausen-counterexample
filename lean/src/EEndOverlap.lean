import EEndLate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! A direct paired-integrand argument for the tail overlap, including
large log mass ratios. The arctangent primitive gives π exactly. -/
noncomputable section
namespace AppendixE.End.Ref.Overlap
open MeasureTheory Real Set Filter Topology AppendixA
set_option maxHeartbeats 2100000

theorem pair {r h : ℝ} (hh : h^2 ≤ r^2) (hu : h^2 ≤ 0.5) (t : ℝ) :
    exp (-(r+t)^2/2)+exp (-(r-t)^2/2) ≤ 2*exp (-h^2/2) := by
  by_cases hs : r^2+t^2-r^2*t^2 ≥ h^2
  · rw [show -(r+t)^2/2 = -(r^2+t^2)/2 + -(r*t) by ring,
      show -(r-t)^2/2 = -(r^2+t^2)/2 + r*t by ring,exp_add,exp_add,←mul_add]
    have hc : exp (-(r*t))+exp (r*t) ≤ 2*exp ((r*t)^2/2) := by
      have hh' := cosh_le_exp_half_sq (r*t)
      rw [cosh_eq] at hh'
      linarith
    apply le_trans (mul_le_mul_of_nonneg_left hc (exp_pos _).le)
    rw [mul_left_comm,←exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  have hr : 1 ≤ r^2 := by
    by_contra! ha
    exact hs (by linarith only [mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg t),hh])
  have ht : 1 ≤ t^2 := by
    by_contra! ha
    exact hs (by linarith only [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hr),hu])
  have hb (z : ℝ) (hz : 4 ≤ z^2) : exp (-z^2/2) ≤ 1/3 := by
    rw [neg_div,exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (z^2/2)]
  have h₁ (x : ℝ) : exp (-x^2/2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hv := (sq_le_sq.mp (show (1:ℝ)^2 ≤ (r*t)^2 by
    rw [mul_pow];nlinarith only [mul_le_mul hr ht (by norm_num) (sq_nonneg _)]))
  rw [abs_one,le_abs] at hv
  rcases hv with hs₁|hs₂
  · linarith only [hb (r+t) (by linarith),h₁ (r-t),hu,add_one_le_exp (-h^2/2)]
  linarith only [hb (r-t) (by linarith),h₁ (r+t),hu,add_one_le_exp (-h^2/2)]

def K (t : ℝ) := exp t/(1+exp t^2)

theorem K_even (t : ℝ) : K (-t) = K t := by
  unfold K
  rw [exp_neg]
  field_simp
  ring

theorem representation {d L r : ℝ} (hr : d*r = L) (t : ℝ) :
    Heat.w d L (d/2+r+t) =
      phi 0 * exp (-d^2/8-L/2) * exp (-(r+t)^2/2)*K (d*t/2) := by
  have he : phi (d/2+r+t) =
      phi 0 * exp (-d^2/8-L/2) * exp (-(r+t)^2/2)*exp (-(d*t/2)) := by
    unfold phi
    rw [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,
      ←exp_add,←exp_add,←hr]
    ring_nf
  rw [Heat.w,Heat.ratio,he,K,show L-d*(d/2+r+t-d/2) = -(d*t/2)+ -(d*t/2) by
    linarith only [hr],exp_add,exp_neg]
  field_simp
  ring

theorem int_w (d L : ℝ) : Integrable (Heat.w d L) volume := by
  simpa only [Free.quartic,zero_mul,add_zero,one_mul] using Heat.int_poly d L 1 0 0 0 0

theorem kernel_upper {d L h : ℝ} (hd : 0 < d) (hh : h^2 ≤ (L/d)^2) (hu : h^2 ≤ 0.5) :
    (∫ y, Heat.w d L y) ≤ π/d * phi 0 * exp (-d^2/8-L/2-h^2/2) := by
  let r := L/d
  let c := d/2+r
  let A := phi 0*exp (-d^2/8-L/2)*exp (-h^2/2)
  let f (t : ℝ) := Heat.w d L (c+t)
  let U (t : ℝ) := (4*A/d)*arctan (exp (d*t/2))
  have ha : 0 < A := by unfold A;exact mul_pos (mul_pos (phi_pos _) (exp_pos _)) (exp_pos _)
  have hr : d*r=L := by unfold r;rw [mul_div_cancel₀ _ hd.ne']
  have df (t : ℝ) : HasDerivAt U (A*2*K (d*t/2)) t := by
    have hx := (((hasDerivAt_id' t).const_mul d).div_const 2).exp
    refine (((hasDerivAt_arctan _).comp t hx).const_mul (4*A/d)).congr_deriv ?_
    unfold K
    field_simp
    ring
  have hpair (t : ℝ) : f t + f (-t) ≤ A*2*K (d*t/2) := by
    unfold f c A
    rw [representation hr,representation hr,show d*(-t)/2= -(d*t/2) by ring,K_even,
      ←add_mul,←mul_add,←sub_eq_add_neg]
    have hp : 0 ≤ K (d*t/2) := by unfold K;positivity
    have hs := mul_le_mul_of_nonneg_left (pair hh hu t)
      (mul_nonneg (phi_pos 0).le (exp_pos (-d^2/8-L/2)).le)
    exact mul_le_mul_of_nonneg_right (by convert hs using 1; ring) hp
  have hi : Integrable f volume := (int_w d L).comp_add_left c
  have hj : Integrable (fun t => f t+f (-t)) volume := hi.add hi.comp_neg
  have ht : (∫ t, f t + f (-t)) ≤ 4*A/d*(π/2) := by
    apply le_of_tendsto (intervalIntegral_tendsto_integral hj
      (show Tendsto (fun x : ℝ => -x) atTop atBot from tendsto_neg_atTop_atBot) tendsto_id)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h₁
    have he := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (by linarith : -t ≤ t)
      (fun x _ => (df x).continuousAt.continuousWithinAt)
      (fun x _ => (df x).hasDerivWithinAt) hj.integrableOn (fun x _ => hpair x)
    apply le_trans he
    unfold U
    rw [←mul_sub]
    exact mul_le_mul_of_nonneg_left
      (sub_le_self _ (arctan_pos.mpr (exp_pos _)).le |>.trans (arctan_lt_pi_div_two _).le)
      (by positivity)
  have hj' : Integrable (fun t => f (-t)) volume := hi.comp_neg
  rw [integral_add hi hj',integral_neg_eq_self] at ht
  unfold f at ht
  rw [integral_add_left_eq_self] at ht
  apply le_trans (b:=(4*A/d*(π/2))/2) (by linarith only [ht])
  unfold A
  rw [sub_eq_add_neg (_-_) (_^2/2),exp_add]
  exact le_of_eq (by ring)

#print axioms kernel_upper
end AppendixE.End.Ref.Overlap

namespace AppendixE.End.Ref.Overlap
open MeasureTheory Real Set Filter Topology AppendixA
set_option maxHeartbeats 2300000

theorem symmetry {d : ℝ} (hd : 0 < d) (L y : ℝ) :
    Heat.w d (-L) (d-y) = exp L*Heat.w d L y := by
  let r := L/d
  have hr : d*r=L := by unfold r;rw [mul_div_cancel₀ _ hd.ne']
  let t := y-(d/2+r)
  have ha : d-y = d/2+-r+-t := by unfold t;ring
  have hb : y = d/2+r+t := by unfold t;ring
  conv_lhs => rw [ha,representation (show d*(-r) = -L by linarith)]
  conv_rhs => rw [hb,representation hr]
  rw [show d*(-t)/2= -(d*t/2) by ring,K_even,show (-r+ -t)^2 = (r+t)^2 by ring,
    show -d^2/8- -L/2=L+(-d^2/8-L/2) by ring,exp_add]
  ring

theorem identity (z : ℝ) :
    B z = M z*(N z-z)^2*(∫ x, Heat.w (N z-z) (L z) x) := by
  let d := N z-z
  have hd : 0 < d := by unfold d;linarith [gap_lower z]
  have hf : A (-N z) = d*∫ x, x*(exp (L z)*Heat.w d (L z) x) := by
    rw [A,reflected,flip_log,show -z - -N z = d by unfold d;ring]
    rw [←integral_add_left_eq_self (fun x => (d-x)*Heat.w d (-L z) x) d]
    rw [←integral_neg_eq_self (fun x => (d-(d+x))*Heat.w d (-L z) (d+x))]
    congr 1
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change (d-(d+ -x))*Heat.w d (-L z) (d+ -x) = x*(exp (L z)*Heat.w d (L z) x)
    rw [←sub_eq_add_neg,symmetry hd,sub_sub_cancel]
  have h₁ : Integrable (fun x => x*Heat.w d (L z) x) volume := by
    simpa only [Free.quartic,zero_mul,zero_add,add_zero,one_mul] using Heat.int_poly d (L z) 0 1 0 0 0
  have hm : M (N z)*exp (L z) = M z := by
    rw [L,exp_log (div_pos (m_pos _) (m_pos _)),mul_div_cancel₀ _ (m_pos _).ne']
  simp_rw [mul_left_comm _ (exp (L z)) _,integral_const_mul] at hf
  have h₂ := integral_add (int_A z) h₁
  change (∫ x, (d-x)*Heat.w d (L z) x+x*Heat.w d (L z) x) = _ at h₂
  simp_rw [←add_mul,sub_add_cancel,integral_const_mul] at h₂
  rw [B,hf,A]
  change M z*(d*∫ x, (d-x)*Heat.w d (L z) x)+
    M (N z)*(d*(exp (L z)*∫ x, x*Heat.w d (L z) x)) = M z*d^2*(∫ x, Heat.w d (L z) x)
  linear_combination (d*∫ x, x*Heat.w d (L z) x)*hm - M z*d*h₂

theorem square_bound {z h : ℝ} (hh : h^2 ≤ (L z/(N z-z))^2) (hu : h^2 ≤ 0.5) :
    (B z)^2 ≤ (N z-z)^2*(π/2)*exp (-(N z-z)^2/4-h^2)*M z*M (N z) := by
  let d := N z-z
  have hd : 0 < d := by unfold d;linarith [gap_lower z]
  have hp : 0 ≤ ∫ x, Heat.w d (L z) x := integral_nonneg fun _ => (Heat.wpos _ _ _).le
  have hs := kernel_upper hd hh hu
  rw [identity,mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hs 2) (sq_nonneg _))
  have hm : exp (-L z) = M (N z)/M z := by
    rw [L,exp_neg,exp_log (div_pos (m_pos _) (m_pos _)),inv_div]
  have he : phi 0^2 = 1/(2*π) := by
    unfold phi
    rw [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,div_pow,one_pow,
      Real.sq_sqrt (by positivity)]
  apply le_of_eq
  rw [mul_pow (_*phi 0),mul_pow (_/d),he,← exp_nat_mul,
    show (↑(2:ℕ):ℝ)*(-d^2/8-L z/2-h^2/2)= -L z+(-d^2/4-h^2) by norm_num;ring,
    exp_add,hm]
  have hp' := m_pos z
  change (M z*d^2)^2*((π/d)^2*(1/(2*π))*(M (N z)/M z*exp (-d^2/4-h^2))) =
    d^2*(π/2)*exp (-d^2/4-h^2)*M z*M (N z)
  field_simp

#print axioms identity
#print axioms square_bound
end AppendixE.End.Ref.Overlap
