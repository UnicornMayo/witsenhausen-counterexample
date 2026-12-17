import EOddsRegular
import EOddsHeat

/-! Adding the two oriented atomic charges identifies the harmonic
overlap before any differentiation. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Filter Topology AppendixA Rank Rank.Overlap
set_option maxHeartbeats 2300000

def atom (d L x : ℝ) := (d-x)*End.Heat.w d L x

theorem atom_int (d L : ℝ) : Integrable (atom d L) volume := by
  convert End.Heat.int_poly d L d (-1) 0 0 0 using 1
  funext x
  unfold atom Free.quartic;ring

variable {d m n : ℝ}

theorem tilt_eq (hm : 0 < m) (hn : 0 < n) (d x : ℝ) :
    m * End.Heat.w d (log (m/n)) x = B (m*phi x) (n*phi (d-x)) := by
  have he : End.Heat.ratio d (log (m/n)) x = (m*phi x)/(n*phi (d-x)) := by
    rw [End.Heat.ratio,exp_sub,exp_log (div_pos hm hn),phi,phi,
      show d*(x-d/2) = -((d-x)^2)/2- -x^2/2 by ring,exp_sub]
    field_simp
  have hp := phi_pos (d-x)
  have hq := phi_pos x
  rw [End.Heat.w,he,B]
  field_simp;ring

theorem atom_eq (hm : 0 < m) (hn : 0 < n) (d : ℝ) :
    m*Price.atomic d (log (m/n))+n*Price.atomic d (-log (m/n)) =
      d^2*(∫ y, B (m*phi y) (n*shifted d y)) := by
  let L := log (m/n)
  have he (x : ℝ) : m*atom d L x + n*atom d (-L) (d-x) = d*B (m*phi x) (n*shifted d x) := by
    have hneg : -L = log (n/m) := by unfold L; rw [←log_inv,inv_div]
    have hh : shifted d x = phi (d-x) := by unfold shifted phi;rw [sub_sq_comm]
    unfold atom
    rw [mul_left_comm m,mul_left_comm n,hneg,tilt_eq hm hn,tilt_eq hn hm,
        sub_sub_cancel,hh,show B (n*phi (d-x)) (m*phi x) = B (m*phi x) (n*phi (d-x)) by
          unfold B; rw [mul_comm,add_comm]]
    ring
  have hi := integral_congr_ae (μ:=volume) (Filter.Eventually.of_forall he)
  rw [integral_add ((atom_int d L).const_mul _) (((atom_int d (-L)).comp_sub_left d).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_sub_left_eq_self] at hi
  change m*(d*∫ y, atom d L y)+n*(d*∫ y, atom d (-L) y) = _
  linarith only [congrArg (fun z => d*z) hi]

def J (d m n u v : ℝ) := ∫ y, grad phi (shifted d) m n u v 0 y

theorem linear_J (hm : 0 < m) (hn : 0 < n) (d u v : ℝ) :
    J d m n u v = u*J d m n 1 0+v*J d m n 0 1 := by
  have hi (x y : ℝ) : Integrable (grad phi (shifted d) m n x y 0) volume :=
    (first phi_law (shifted_law d) (by simpa using hm) (by simpa using hn)).1
  unfold J
  rw [←integral_const_mul,←integral_const_mul,
    ←integral_add ((hi 1 0).const_mul u) ((hi 0 1).const_mul v)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [grad,B₁,w,mul_zero,add_zero,zero_mul,one_mul]
  ring

#print axioms atom_eq
#print axioms linear_J
end AppendixE.Odds.Arc
