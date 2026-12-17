import ESwitches
import EStateLaw
import ESpaceMass
import Mathlib.Analysis.Convex.Deriv

/-! Endpoint density and physical odds estimates for moving switches.
Normalizing a state interval at its left endpoint gives I. -/
noncomputable section
namespace AppendixE.Odds
open Real Set MeasureTheory AppendixD.Force AppendixA
set_option maxHeartbeats 2000000

def I (x w : ℝ) := (G (x+w)-G x)/γ x
def E (x w : ℝ) := exp (-(2*x*w+w^2)/50)
def T (x : ℝ) := Space.G x/γ x
def logRatio (c : Cuts) := log ((G (c 1)-G (c 0))/(G (c 2)-G (c 1)))

variable {x y a b w z : ℝ}

theorem delta (x y : ℝ) : G y-G x = Space.G x-Space.G y := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x) (b:=y)
    (fun t _ => (Space.G_deriv t).neg) (gammaCont.intervalIntegrable x y).neg.neg
  rw [G_all]
  simpa only [Pi.neg_apply,neg_neg,neg_sub_neg] using hh

theorem I_pos (hw : 0 < w) (x : ℝ) : 0 < I x w := by
  rw [I,delta]
  exact div_pos (Space.M_pos (by linarith : x < x+w)) (gamma_pos _)

theorem I_mono (x : ℝ) (hw : w ≤ z) : I x w ≤ I x z := by
  unfold I
  rw [delta,delta]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (Space.G_anti (by linarith : x+w ≤ x+z)) _)
    (gamma_pos _).le

theorem reflected (x : ℝ) : γ (-x) = γ x := by
  rw [gamma_ratio x (-x),neg_sq,sub_self,zero_div,exp_zero,mul_one]

theorem backward (x w : ℝ) :
    I (-x) w = (G x - G (x-w))/γ x := by
  rw [I,reflected,G_all,G_all]
  have hh := intervalIntegral.integral_comp_neg (a:=-x) (b:=-x+w) γ
  simp only [show (fun t => γ (-t)) = γ from funext reflected,
    neg_neg,show -(-x+w)=x-w by ring] at hh
  rw [hh]

theorem E_ratio (x w : ℝ) : γ (x+w) = γ x * E x w := by
  rw [gamma_ratio x (x+w),E,show (x^2-(x+w)^2)/50=-(2*x*w+w^2)/50 by ring]

theorem integral (x w : ℝ) : I x w = ∫ t in (0:ℝ)..w, E x t := by
  rw [I,G_all,show (∫ t in x..x+w, γ t) = ∫ t in (0:ℝ)..w, γ (x+t) by
    rw [intervalIntegral.integral_comp_add_left,add_zero]]
  simp_rw [E_ratio x]
  rw [intervalIntegral.integral_const_mul,mul_div_cancel_left₀ _ (gamma_pos x).ne']

theorem I_anti (hw : 0 ≤ w) (hxy : x ≤ y) : I y w ≤ I x w := by
  rw [integral,integral]
  apply intervalIntegral.integral_mono_on hw
    ((show Continuous (E y) by unfold E; fun_prop).intervalIntegrable _ _)
    ((show Continuous (E x) by unfold E; fun_prop).intervalIntegrable _ _)
  intro t ht
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hxy ht.1])

theorem I_tail (x w : ℝ) : I x w = T x-E x w*T (x+w) := by
  rw [I,delta,T,T,E_ratio]
  have hp : 0 < E x w := exp_pos _
  have hg := gamma_pos x
  unfold γ
  field_simp

theorem I_back (x w : ℝ) : I (-x) w = E (-x) w*T (x-w)-T x := by
  have he : γ (x-w) = γ x * E (-x) w := by
    rw [←reflected (x-w),show -(x-w) = -x+w by ring,E_ratio,reflected]
  rw [backward,delta,T,T,he]
  have hp : 0 < E (-x) w := exp_pos _
  have hg := gamma_pos x
  unfold γ
  field_simp

#print axioms I_tail
#print axioms I_anti
end AppendixE.Odds
