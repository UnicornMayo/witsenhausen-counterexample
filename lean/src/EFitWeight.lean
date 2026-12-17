import EFitLight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace AppendixE.Fit
open Real Filter Topology MeasureTheory AppendixA
set_option maxHeartbeats 2000000

structure Pair where
  m : ℝ
  n : ℝ
  d : ℝ
  pm : 0 < m
  pn : 0 < n
  lo : 5.8 ≤ d
  hi : d ≤ 8.5

namespace Pair
variable (P : Pair) (x : ℝ)

def rev : Pair := ⟨P.n,P.m,P.d,P.pn,P.pm,P.lo,P.hi⟩
def p (x : ℝ) := P.m*phi x + P.n*phi (P.d-x)
def r (x : ℝ) := P.n*phi (P.d-x)/P.p x
def s (x : ℝ) := 1-P.r x
def aR (x : ℝ) := P.d * P.r x * P.s x
def root (x : ℝ) := √P.n / √P.m * exp (P.d*(x-P.d/2)/2)
def mix (F G : ℝ → ℝ) (x : ℝ) := P.s x * F x + P.r x * G (P.d-x)
def left (F V : ℝ → ℝ) (x : ℝ) := P.s x*(V x-P.d*P.r x*F x)
def right (F V : ℝ → ℝ) (x : ℝ) := P.r x*(P.d*P.s x*F (P.d-x)-V (P.d-x))

theorem pos : 0 < P.p x :=
  add_pos (mul_pos P.pm (phi_pos _)) (mul_pos P.pn (phi_pos _))

theorem pd : 0 < P.d := lt_of_lt_of_le (by norm_num) P.lo

theorem pr : P.p x * P.r x = P.n * phi (P.d-x) := mul_div_cancel₀ _ (P.pos x).ne'

theorem ps : P.p x * P.s x = P.m * phi x := by
  unfold s; rw [mul_sub,mul_one,P.pr]; unfold p; ring

theorem rev_p : P.rev.p (P.d-x) = P.p x := by simp [p,rev,add_comm]

theorem rev_r : P.rev.r (P.d-x) = P.s x := by
  unfold r
  rw [P.rev_p,show P.rev.d = P.d from rfl,sub_sub_cancel,div_eq_iff (P.pos x).ne',
    mul_comm (P.s x),P.ps]
  rfl

theorem rev_s : P.rev.s (P.d-x) = P.r x := by
  rw [s,P.rev_r,s,sub_sub_cancel]

theorem rpos : 0 < P.r x := div_pos (mul_pos P.pn (phi_pos _)) (P.pos _)
theorem spos : 0 < P.s x := (P.rev_r x) ▸ P.rev.rpos _
theorem rle : P.r x ≤ 1 := sub_nonneg.mp (P.spos x).le
theorem sle : P.s x ≤ 1 := sub_le_self _ (P.rpos x).le
theorem mr : Mod P.r := Mod.unit (fun y => (P.rpos y).le) P.rle
theorem ms : Mod P.s := Mod.unit (fun y => (P.spos y).le) P.sle
theorem odds : P.m * phi x * P.root x = √P.m * √P.n * phi (P.d/2)*exp (-(x-P.d/2)^2/2) := by
  have h := Real.sqrt_pos.mpr P.pm
  have hm := Real.sq_sqrt P.pm.le
  have eq : P.m* (√P.n/√P.m) = √P.m*√P.n := by field_simp; rw [hm]; ring
  unfold root phi
  rw [show P.m*(exp (-(x^2)/2)/√(2*π))*(√P.n/√P.m*exp (P.d*(x-P.d/2)/2)) =
    (P.m*(√P.n/√P.m))*(exp (-(x^2)/2)*exp (P.d*(x-P.d/2)/2))/√(2*π) by ring,
    eq,← exp_add,show -(x^2)/2+P.d*(x-P.d/2)/2 = -((P.d/2)^2)/2 + -(x-P.d/2)^2/2 by ring,
    exp_add]
  ring

theorem odds_sq : P.m*phi x*P.root x^2 = P.n*phi (P.d-x) := by
  have hm := P.pm
  unfold root
  rw [mul_pow,div_pow,sq_sqrt P.pm.le,sq_sqrt P.pn.le,←exp_nat_mul]
  unfold phi
  rw [show -((P.d-x)^2)/2 = -x^2/2+(2:ℕ)*(P.d*(x-P.d/2)/2) by norm_num;ring,exp_add]
  field_simp

theorem root_pos : 0 < P.root x := mul_pos
  (div_pos (sqrt_pos.mpr P.pn) (sqrt_pos.mpr P.pm)) (exp_pos _)

theorem r_root : P.r x = P.root x ^ 2 / (1+P.root x ^ 2) := by
  unfold r p
  rw [← P.odds_sq,div_eq_div_iff (by have := P.pm; have := phi_pos x; positivity) (by positivity)]
  ring

theorem dr : HasDerivAt P.r (P.aR x) x := by
  have h := ((Free.dphi (P.d-x)).comp x ((hasDerivAt_id' x).const_sub P.d)).const_mul P.n
  have hh := ((Free.dphi x).const_mul P.m).add h
  refine (h.div hh (P.pos x).ne').congr_deriv ?_
  simp only [Function.comp_apply,Pi.add_apply,aR,s,r,p]
  have h₀ : 0 ≠ P.m*phi x + P.n*phi (P.d-x) := (P.pos x).ne
  field_simp
  ring

theorem ds : HasDerivAt P.s (-P.aR x) x := (P.dr x).const_sub 1

theorem dp : HasDerivAt P.p ((P.d*P.r x-x)*P.p x) x := by
  have h := ((Free.dphi (P.d-x)).comp x ((hasDerivAt_id' x).const_sub P.d)).const_mul P.n
  refine (((Free.dphi x).const_mul P.m).add h).congr_deriv ?_
  rw [sub_mul,mul_assoc P.d,mul_comm (P.r x),P.pr]
  unfold p
  ring

theorem droot : HasDerivAt P.root (P.d/2*P.root x) x := by
  have i := (((((hasDerivAt_id' x).sub_const (P.d/2)).const_mul P.d).div_const 2).exp).const_mul
    (√P.n/√P.m)
  exact i.congr_deriv (by unfold root;ring)

theorem droot' : HasDerivAt (fun y => arctan (P.root y))
    (P.d/2 * (P.root x / (1+P.root x^2))) x :=
  (P.droot x).arctan.congr_deriv (by ring)

theorem rootlim : Tendsto (fun y => arctan (P.root y)) atBot (𝓝 0) ∧
    Tendsto (fun y => arctan (P.root y)) atTop (𝓝 (π/2)) := by
  have h := P.pd
  have hm := sqrt_pos.mpr P.pm
  have hn := sqrt_pos.mpr P.pn
  have l : Tendsto (fun y => P.d*(y-P.d/2)/2) atBot atBot := by
    refine tendsto_atBot.2 fun c => ?_
    filter_upwards [eventually_le_atBot (2*c/P.d+P.d/2)] with y hy
    have hh := (le_div_iff₀ h).mp (show y-P.d/2 ≤ 2*c/P.d by linarith)
    linarith
  have u : Tendsto (fun y => P.d*(y-P.d/2)/2) atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [eventually_ge_atTop (2*c/P.d+P.d/2)] with y hy
    have hh := (div_le_iff₀ h).mp (show 2*c/P.d ≤ y-P.d/2 by linarith)
    linarith
  have hl := (tendsto_exp_atBot.comp l).const_mul (√P.n/√P.m)
  rw [mul_zero] at hl
  have hu := (tendsto_exp_atTop.comp u).const_mul_atTop (div_pos hn hm)
  exact ⟨by simpa only [arctan_zero] using! (continuous_arctan.tendsto 0).comp hl,
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hu⟩

end Pair
end AppendixE.Fit
