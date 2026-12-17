import EOddsRows
import ESpaceLogistic
import ERank
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! The overlap curvature of two Gaussian atoms. Pairing opposite
log odds cancels the linear tilt. The remaining cosh is controlled
by its Gaussian majorant whenever the log ratio has modulus at most d. -/
noncomputable section
namespace AppendixE.Odds
open Real Set MeasureTheory AppendixA AppendixD Rank Rank.Overlap
open Space (K K_pos K_neg K3_int K_third K_cont K_cos)
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000

def shifted (d : ℝ) (x : ℝ) := phi (x-d)
def massK (d m n : ℝ) := d^2*kappa phi (shifted d) m n
def cap (d L : ℝ) := π*d/4 * phi (d/2) * exp (-L^2/(2*d^2))
def scaledK (d L : ℝ) := π*d/4 * phi (d/2+L/d)
def core (d L t : ℝ) := exp (-(((t+L)/d)^2)/2)*K t^3
def relative (m n : ℝ) := m*exp (-log (m/n)/2)

variable {d L m n t : ℝ}

theorem phi_law : Rank.Overlap.Law phi :=
  ⟨fun _ => phi_pos _,by unfold phi; fun_prop,
    by rw [←show NormalTail.φ = phi from funext normal_phi]; exact NormalTail.int_phi⟩

theorem shifted_law (d : ℝ) : Rank.Overlap.Law (shifted d) := by
  refine ⟨fun _ => phi_pos _,by unfold shifted phi; fun_prop,?_⟩
  have he : (∫ y, shifted d y) = 1 := by
    unfold shifted; rw [integral_sub_right_eq_self,phi_integral]
  exact Integrable.of_integral_ne_zero (by rw [he]; norm_num)

theorem massK_pos (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) :
    0 < massK d m n :=
  mul_pos (sq_pos_of_pos hd) (Rank.kappa_pos phi_law (shifted_law d) hm hn)

theorem relative_pos (hm : 0 < m) (n : ℝ) : 0 < relative m n :=
  mul_pos hm (exp_pos _)

theorem relative_swap (hm : 0 < m) (hn : 0 < n) :
    relative m n = n*exp (log (m/n)/2) := by
  have he : exp (log (m/n)/2) = exp (log (m/n))*exp (-log (m/n)/2) := by
    rw [←exp_add]; congr 1; ring
  unfold relative
  rw [he,exp_log (div_pos hm hn),←mul_assoc,mul_div_cancel₀ _ hn.ne']

theorem cap_pos (hd : 0 < d) (L : ℝ) : 0 < cap d L :=
  mul_pos (mul_pos (by positivity) (phi_pos _)) (exp_pos _)

theorem scaledK_eq (hd : 0 < d) (L : ℝ) :
    scaledK d L = cap d L * exp (-L/2) := by
  unfold scaledK cap phi
  rw [show -((d/2+L/d)^2)/2 = -(d/2)^2/2+ -L^2/(2*d^2)+ -L/2 by field_simp; ring,
    exp_add _ (-L/2),exp_add]
  ring

theorem core_int (d L : ℝ) : Integrable (core d L) volume := by
  have hf : Continuous (core d L) := by have := K_cont; unfold core; fun_prop
  apply K3_int.mono_nonneg hf.aestronglyMeasurable
  · exact .of_forall fun t => mul_nonneg (exp_pos _).le (pow_nonneg (K_pos _).le _)
  refine .of_forall fun t => ?_
  exact mul_le_of_le_one_left (pow_nonneg (K_pos _).le 3)
    (exp_le_one_iff.mpr (by nlinarith))

theorem core_bound (hd : 0 < d) (hl : |L| ≤ d) :
    (∫ t, core d L t) ≤ exp (-L^2/(2*d^2)) * (π/8) := by
  have hp (t : ℝ) : core d L t + core d L (-t) ≤
      2*exp (-L^2/(2*d^2))*K t^3 := by
    let z := t*L/d^2
    have hh : cosh z ≤ exp (t^2/(2*d^2)) := by
      apply (cosh_le_exp_half_sq _).trans
      apply exp_le_exp.mpr
      have he := pow_le_pow_left₀ (abs_nonneg _) hl 2
      rw [sq_abs] at he
      unfold z; field_simp
      nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg t)]
    have hx := mul_le_mul_of_nonneg_left hh (exp_pos (-(t^2/(2*d^2)))).le
    rw [←exp_add,neg_add_cancel,exp_zero] at hx
    rw [core,core,K_neg,←add_mul]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (K_pos t).le _)
    have h₁ : -(((t+L)/d)^2)/2 = -L^2/(2*d^2)+(-(t^2/(2*d^2))+ -z) := by
      unfold z; field_simp; ring
    have h₂ : -(((-t+L)/d)^2)/2 = -L^2/(2*d^2)+(-(t^2/(2*d^2))+z) := by
      unfold z; field_simp; ring
    rw [h₁,h₂,exp_add,exp_add,exp_add,exp_add]
    rw [cosh_eq] at hx
    linarith only [mul_le_mul_of_nonneg_left hx (exp_pos (-L^2/(2*d^2))).le]
  have hi := core_int d L
  have hh := integral_mono (hi.add hi.comp_neg)
    (K3_int.const_mul (2*exp (-L^2/(2*d^2)))) (fun t => hp t)
  simp only [Pi.add_apply] at hh
  rw [integral_add hi hi.comp_neg,integral_neg_eq_self,integral_const_mul,K_third] at hh
  linarith only [hh]

theorem identity (hm : 0 < m) (hn : 0 < n) (x t : ℝ) (ht : t=d*(x-d/2)-log (m/n))
    (hd : 0 < d) :
    2*((m*phi x)*(n*shifted d x))^2/(m*phi x+n*shifted d x)^3 =
      2*relative m n*phi (d/2) * core d (log (m/n)) t := by
  let L := log (m/n)
  let U := exp (-(((t+L)/d)^2)/2)
  let R := relative m n*phi (d/2)*U
  have hu : (t+L)/d=x-d/2 := by unfold L; rw [ht,sub_add_cancel,mul_div_cancel_left₀ _ hd.ne']
  have ha : m*phi x=R*exp (-t/2) := by
    unfold R relative U phi
    rw [hu,ht,show -(x^2)/2 = -log (m/n)/2 + -(d/2)^2/2 +
      -((x-d/2)^2)/2 + -(d*(x-d/2)-log (m/n))/2 by ring,
      exp_add,exp_add,exp_add]
    ring
  have hb : n*shifted d x=R*exp (t/2) := by
    unfold R U shifted phi
    rw [hu,ht,relative_swap hm hn,show -((x-d)^2)/2 = log (m/n)/2 + -(d/2)^2/2 +
      -((x-d/2)^2)/2 + (d*(x-d/2)-log (m/n))/2 by ring,
      exp_add,exp_add,exp_add]
    ring
  have hr : 0 < R := mul_pos (mul_pos (relative_pos hm n) (phi_pos _)) (exp_pos _)
  have hk : (exp (-t/2)+exp (t/2))*K t=1 := by
    rw [add_comm,neg_div,←cosh_sub_sinh,←cosh_add_sinh]
    linarith only [K_cos t]
  have ht' : exp (-t/2)*exp (t/2)=1 := by
    rw [←exp_add,show -t/2+t/2=0 by ring,exp_zero]
  rw [ha,hb,show R*exp (-t/2)*(R*exp (t/2)) = R^2 by
      rw [mul_mul_mul_comm,ht',mul_one,sq],
    ←mul_add,div_eq_iff (by positivity)]
  change _ = 2*relative m n*phi (d/2) * (U*K t^3) * _
  have hh := congrArg (fun y : ℝ => y^3) hk
  simp only [mul_pow,one_pow] at hh
  change 2 * (R^2)^2 = _
  calc
    _ = (2*R*K t^3)*(R*(exp (-t/2)+exp (t/2)))^3 := by
      linarith only [congrArg (fun y : ℝ => 2*R^4*y) hh]
    _ = _ := by unfold R; ring

#print axioms core_bound
end AppendixE.Odds
