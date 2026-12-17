import DForceMoments
import DScalar
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Endpoint interpolation for the control cost saving. A homogeneous
quartic proves the only rational secant that is needed here. -/
noncomputable section
namespace AppendixD.Force
open MeasureTheory Set Real Bayes NormalTail
set_option maxHeartbeats 2000000

structure Mix (y u v : ℝ) : Prop where
  fst : 0 ≤ u
  snd : 0 ≤ v
  add : u+v = 1
  level : y = u*7.50+v*25.22

variable {y u v : ℝ}

theorem mix_ex {y : ℝ} (hl : 7.50 ≤ y) (hu : y ≤ 25.22) :
    ∃ u v, Mix y u v :=
  ⟨(25.22-y)*25/443,(y-7.50)*25/443,by constructor <;> linarith⟩

theorem Mix.x (h : Mix y u v) : (y+4.40)/5 = u*2.38+v*5.924 := by
  linarith only [h.level,h.add]

theorem Mix.xpos (h : Mix y u v) : 0 < (y+4.40)/5 := by
  linarith only [h.x,h.fst,h.snd,h.add]

theorem Mix.weighted_exp (h : Mix y u v) (a b : ℝ) :
    exp (u*a+v*b) ≤ u*exp a+v*exp b :=
  convexOn_exp.2 (mem_univ a) (mem_univ b) h.fst h.snd h.add

theorem Mix.excess (h : Mix y u v) :
    excessBound ((y+4.40)/5) ≤ u*1.707+v*0.802 := by
  let x := (y+4.40)/5
  have hx : 0 < x := h.xpos
  have hh : 0 ≤ 0.003831304*u^4+25.7483127216*u^3*v+96.96328888608*u^2*v^2+
      111.521115677248*u*v^3+0.018574277248*v^4 := by
    have hu := h.fst
    have hv := h.snd
    positivity
  have he : (u*1.707+v*0.802)*x*(x^2+5*(u+v)^2) - (5*x^2+15*(u+v)^2)*(u+v)^2 =
      0.003831304*u^4+25.7483127216*u^3*v+96.96328888608*u^2*v^2+
      111.521115677248*u*v^3+0.018574277248*v^4 := by
    unfold x
    rw [h.x]
    ring
  rw [← he,h.add] at hh
  change excessBound x ≤ _
  unfold excessBound
  field_simp
  linarith only [hh]

theorem exp_ratio {x : ℝ} (hx : 0 < x) :
    exp (-x*4.311/5)/x^2 = exp (-x*4.311/5-2*log x) := by
  rw [exp_sub,show 2*log x = log x+log x by ring,exp_add,exp_log hx,sq]

theorem Mix.overshoot (h : Mix y u v) :
    exp (-((y+4.40)/5)*4.311/5)/((y+4.40)/5)^2 ≤
      u*(0.129/2.38^2)+v*(0.0061/5.924^2) := by
  let x := (y+4.40)/5
  have hlog : u*log 2.38+v*log 5.924 ≤ log x := by
    unfold x
    rw [h.x]
    exact strictConcaveOn_log_Ioi.concaveOn.2
      (show (2.38:ℝ) ∈ Ioi 0 by norm_num) (show (5.924:ℝ) ∈ Ioi 0 by norm_num)
      h.fst h.snd h.add
  rw [exp_ratio h.xpos]
  refine le_trans ?_ ((h.weighted_exp (-2.38*4.311/5-2*log 2.38)
    (-5.924*4.311/5-2*log 5.924)).trans ?_)
  · rw [exp_le_exp]
    unfold x at hlog
    linarith only [hlog,h.x]
  rw [← exp_ratio (by norm_num : (0:ℝ) < 2.38),← exp_ratio (by norm_num : (0:ℝ) < 5.924)]
  exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right tail_exp.1
    (by positivity)) h.fst) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right tail_exp.2
      (by positivity)) h.snd)

def savings (x : ℝ) := 0.04*((4.311-3.80)*(4.311+3.80-2*excessBound x) -
  50*exp (-x*4.311/5)/x^2)

theorem Mix.reduction (h : Mix y u v) :
    u*0.050+v*0.1326 ≤ savings ((y+4.40)/5) := by
  unfold savings
  rw [mul_div_assoc 50]
  linarith only [h.excess,h.overshoot,h.add,h.fst,h.snd]

theorem Mix.hazard (h : Mix y u v) :
    gamma (y+4.40) ≤ 1.22*Q ((y+4.40)/5) := by
  let x := (y+4.40)/5
  have hm : x/5+excessBound x/25 ≤ 1.22 := by
    unfold x
    linarith only [h.excess,h.x,h.add,h.fst,h.snd]
  rw [gamma,← normal_phi]
  change φ x/5 ≤ 1.22*Q x
  linarith only [first_bound (x:=x) h.xpos,mul_le_mul_of_nonneg_right hm (Q_pos (x:=x) h.xpos).le]

end AppendixD.Force
