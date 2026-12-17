import DForceSource
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The lower affine hazard bound from a single Gaussian tail
polynomial, and its integrated version. -/
noncomputable section
namespace AppendixE.Space
open AppendixA AppendixD Bayes Force Real Set MeasureTheory NormalTail Filter Topology
set_option maxHeartbeats 2200000

def H (x : ℝ) := 0.93*x+2.46
def G (x : ℝ) := Q (x/5)
def P (x : ℝ) := (0.93*x^2/2+2.46*x)/25

theorem hazard_poly {x : ℝ} (hx : 0 ≤ x) :
    (0.93*x+0.492)*Cubic.D x ≤ Cubic.C x := by
  rcases le_total x 3 with h|h
  · have hh : 0 ≤ 3-x := by linarith
    have ht : 0 ≤ 47280*(3-x)^7+439752*x*(3-x)^6+1643148*x^2*(3-x)^5+
        3229116*x^3*(3-x)^4+3340428*x^4*(3-x)^3+1561662*x^5*(3-x)^2+
        57828*x^6*(3-x)+11244*x^7 := by positivity
    unfold Cubic.D Cubic.C
    linarith only [ht]
  have hh : 0 ≤ x-3 := by linarith
  have ht : 0 ≤ 11244+6960*(x-3)+161202*(x-3)^2+147926*(x-3)^3+58284*(x-3)^4+
      12292*(x-3)^5+1398*(x-3)^6+70*(x-3)^7 := by positivity
  unfold Cubic.D Cubic.C
  linarith only [ht]

theorem G_pos {x : ℝ} (hx : 0 < x) : 0 < G x := Q_pos (by positivity)
theorem G_mass (x : ℝ) : (right x).real univ = G x := by
  simpa [G,show 5*(x/5) = x by ring] using Force.mass (x/5)

theorem hazard {x : ℝ} (hx : 0 < x) : H x * G x ≤ 25 * gamma x := by
  have h := hazard_poly (x:=x/5) (by positivity)
  have hm := Cubic.upper (x/5)
  have hg := G_pos hx
  have ht := mul_le_mul_of_nonneg_right h hg.le
  unfold G H gamma
  unfold G at ht
  rw [←normal_phi]
  apply le_of_mul_le_mul_left _ (show 0 < Cubic.D (x/5) by unfold Cubic.D; positivity)
  linarith only [ht,hm]

theorem hazard_upper {x : ℝ} (hx : 0 < x) : 25*gamma x ≤ (x+25/x)*G x := by
  unfold G gamma
  rw [←normal_phi]
  field_simp
  have h := mills (x/5)
  rw [div_le_iff₀ (by positivity)] at h
  linarith only [h]

theorem G_deriv (x : ℝ) : HasDerivAt G (-gamma x) x := by
  have he : Q = fun y => (∫ t in Ioi (0:ℝ), φ t) - (∫ t in (0:ℝ)..y, φ t) := by
    ext y
    rw [Q,integral_Ici_eq_integral_Ioi,←intervalIntegral.integral_Ioi_sub_Ioi'
      int_phi.integrableOn int_phi.integrableOn]
    ring
  have hd := intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=x/5)
    int_phi.intervalIntegrable int_phi.aestronglyMeasurable.stronglyMeasurableAtFilter
    (phi_deriv _).continuousAt
  unfold G gamma
  rw [he,←normal_phi]
  exact ((hd.const_sub (∫ t in Ioi (0:ℝ), φ t)).comp x ((hasDerivAt_id' x).div_const 5)).congr_deriv (show _= -(φ (x/5)/5) by ring)

theorem hazard_ratio {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    exp ((y-x)*H ((x+y)/2)/25) * G y ≤ G x := by
  let f := fun t => exp (P t) * G t
  have hd (t : ℝ) : HasDerivAt f (exp (P t) * (H t*G t-25*gamma t)/25) t := by
    have he : HasDerivAt P (H t/25) t := by
      unfold P H
      exact ((((((hasDerivAt_id' t).pow 2).const_mul 0.93).div_const 2).add
        ((hasDerivAt_id' t).const_mul 2.46)).div_const 25).congr_deriv (by norm_num; ring)
    exact (he.exp.mul (G_deriv t)).congr_deriv (by ring)
  have ha : AntitoneOn f (Ici x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x)
      (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (exp_pos _).le (sub_nonpos.mpr (hazard (hx.trans_le (interior_subset ht))))) (by norm_num)
  have hb := ha self_mem_Ici (mem_Ici.mpr hy) hy
  rw [show (y-x)*H ((x+y)/2)/25=P y-P x by unfold H P; ring,exp_sub,div_mul_eq_mul_div,
    div_le_iff₀ (exp_pos _),mul_comm (G x)]
  exact hb

#print axioms hazard
#print axioms hazard_ratio
end AppendixE.Space
