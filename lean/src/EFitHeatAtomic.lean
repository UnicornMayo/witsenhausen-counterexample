import EFitHeatJet

/-! The first two endpoint derivatives of the optimized binary overlap
are the oriented atomic prices. The rate derivative on those atomic
terms has already canceled. -/
noncomputable section
namespace AppendixE.Fit.Heat
open Real MeasureTheory AppendixA Odds Odds.Arc End.Heat
set_option maxHeartbeats 3300000
set_option maxRecDepth 8200

theorem atomic (d L : ℝ) : Price.atomic d L = d^2*m d 0 L - d*m d 1 L := by
  have he (x : ℝ) : (d-x)*w d L x=d*(x^0*w d L x)-x^1*w d L x := by ring
  unfold Price.atomic m
  simp_rw [he]
  rw [integral_sub ((int_m d L 0).const_mul d) (int_m d L 1),integral_const_mul];ring

theorem second (d L : ℝ) : alpha d L =
    d/2*(d*herm d 2 L-herm d 3 L-4*herm d 1 L) := by
  have he (x : ℝ) : p₂ d x*w d L x=
      d*(x^2*w d L x)-x^3*w d L x-x^1*w d L x-d*(x^0*w d L x) := by
    unfold p₂;ring
  have ha : Integrable (fun x => d*(x^2*w d L x)-x^3*w d L x) volume :=
    ((int_m d L 2).const_mul d).sub (int_m d L 3)
  have hb : Integrable (fun x => d*(x^2*w d L x)-x^3*w d L x-x^1*w d L x) volume :=
    ha.sub (int_m d L 1)
  simp only [alpha,he,herm,m]
  rw [integral_sub hb ((int_m d L 0).const_mul d),integral_sub ha (int_m d L 1),
    integral_sub ((int_m d L 2).const_mul d) (int_m d L 3),integral_const_mul,integral_const_mul]
  ring

theorem third (d L : ℝ) : beta d L =
    d/6*(d*herm d 3 L-herm d 4 L-6*herm d 2 L) := by
  have he (x : ℝ) : p₃ d x*w d L x=
      d*(x^3*w d L x)-x^4*w d L x-(3*d)*(x^1*w d L x)+3*(x^0*w d L x) := by
    unfold p₃;ring
  have ha : Integrable (fun x => d*(x^3*w d L x)-x^4*w d L x) volume :=
    ((int_m d L 3).const_mul d).sub (int_m d L 4)
  have hb : Integrable (fun x => d*(x^3*w d L x)-x^4*w d L x-(3*d)*(x^1*w d L x)) volume :=
    ha.sub ((int_m d L 1).const_mul _)
  simp only [beta,he,herm,m]
  rw [integral_add hb ((int_m d L 0).const_mul _),integral_sub ha ((int_m d L 1).const_mul _),
    integral_sub ((int_m d L 3).const_mul d) (int_m d L 4),integral_const_mul,integral_const_mul,
    integral_const_mul]
  ring

theorem grad_alpha {d : ℝ} (hd : 0 < d) (L : ℝ) :
    deriv (alpha d) L = (-d*herm d 3 L+herm d 4 L+4*herm d 2 L)/2 := by
  rw [show alpha d = fun t => d/2*(d*herm d 2 t-herm d 3 t-4*herm d 1 t)
    from funext (second d)]
  have h := herm_d hd L
  refine (HasDerivAt.deriv ?_)
  refine (((((h 2 (by decide)).const_mul d).sub (h 3 (by decide))).sub
    ((h 1 (by decide)).const_mul 4)).const_mul _).congr_deriv ?_
  norm_num
  field_simp
  ring

theorem grad_beta {d : ℝ} (hd : 0 < d) (L : ℝ) :
    deriv (beta d) L = (-d*herm d 4 L+herm d 5 L+6*herm d 3 L)/6 := by
  rw [show beta d = fun t => d/6*(d*herm d 3 t-herm d 4 t-6*herm d 2 t)
    from funext (third d)]
  have h := herm_d hd L
  refine (HasDerivAt.deriv ?_)
  refine (((((h 3 (by decide)).const_mul d).sub (h 4 (by decide))).sub
    ((h 2 (by decide)).const_mul 6)).const_mul _).congr_deriv ?_
  norm_num
  field_simp
  ring

open Rank.Overlap in
theorem atomic_left {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    d^2*J d a b 1 0 = Price.atomic d (log (a/b)) := by
  let L := log (a/b)
  have he (x : ℝ) : grad phi (shifted d) a b 1 0 0 x =
      x^0*End.Heat.w d L x+x^0*w₁ d L x := by
    have hr : End.Heat.ratio d L x = (a*phi x)/(b*shifted d x) := by
      rw [End.Heat.ratio,exp_sub,exp_log (div_pos ha hb),shifted,phi,phi,
        show d*(x-d/2) = -((x-d)^2)/2- -x^2/2 by ring,exp_sub]
      field_simp
    have hp : 0 < shifted d x := phi_pos _
    have hq := phi_pos x
    simp only [grad,B₁,Rank.Overlap.w,mul_zero,add_zero,zero_mul,one_mul,pow_zero,
      w₁,frac,End.Heat.w,hr]
    field_simp
    ring
  have hh := (natural d L 0).unique (recurrence hd L 0)
  norm_num only [Nat.cast_zero,zero_mul,zero_sub,zero_add] at hh
  rw [J,atomic]
  simp_rw [he]
  rw [integral_add (int_m d L 0) (int_m₁ d L 0),hh]
  change d^2*(m d 0 L+ -m d 1 L/d)=d^2*m d 0 L-d*m d 1 L
  field_simp
  ring

open Rank.Overlap in
theorem atomic_right {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    d^2*J d a b 0 1 = Price.atomic d (-log (a/b)) := by
  rw [←log_inv,inv_div,←atomic_left hd hb ha,J,J,
    ←integral_sub_left_eq_self (grad phi (shifted d) b a 1 0 0) volume d]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hh : shifted d x = phi (d-x) := by unfold shifted phi;rw [sub_sq_comm]
  have he : shifted d (d-x)=phi x := by unfold shifted phi;rw [show d-x-d= -x by ring,neg_sq]
  simp only [grad,B₁,Rank.Overlap.w,mul_zero,add_zero,zero_mul,one_mul,he,hh]
  ring

#print axioms atomic_left
#print axioms grad_beta
end AppendixE.Fit.Heat
