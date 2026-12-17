import EEndPosterior
import AFinishExp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A one-sided exponential quadratic bound with a uniform second-moment
coefficient, and joint posterior displacements. -/
noncomputable section
namespace AppendixE.Space
open Real Set AppendixA.Finish AppendixE.End
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500

theorem exp_quad {x : ℝ} (hx : x ≤ 1.20) :
    exp x ≤ 1+x+0.78*x^2 := by
  let f := fun t : ℝ => (1+t+0.78*t^2)*exp (-t)
  have hd (t : ℝ) : HasDerivAt f (t*(0.56-0.78*t)*exp (-t)) t := by
    exact ((((hasDerivAt_id' t).const_add 1).add (((hasDerivAt_id' t).pow 2).const_mul 0.78)).mul
      (hasDerivAt_id' t).neg.exp).congr_deriv (by norm_num; ring)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hz : f 0=1 := by norm_num [f]
  have hu : 1 ≤ f 1.20 := by
    unfold f
    rw [exp_neg,←div_eq_mul_inv,one_le_div (exp_pos _)]
    apply exp_upper <;> norm_num [trial]
  have he : 1 ≤ f x := by
    rcases le_total x 0 with h|h
    · have hm : AntitoneOn f (Iic 0) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) hc.continuousOn
          (fun t _ => (hd t).hasDerivWithinAt)
        intro t ht
        have ht' : t ≤ 0 := mem_Iic.mp (interior_subset ht)
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht'
          (by linarith)) (exp_pos _).le
      exact hz.ge.trans (hm h self_mem_Iic h)
    let a : ℝ := 28/39
    rcases le_total x a with ha|ha
    · have hm : MonotoneOn f (Icc 0 a) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
          (fun t _ => (hd t).hasDerivWithinAt)
        intro t ht
        have ht' : t ∈ Icc 0 a := interior_subset ht
        exact mul_nonneg (mul_nonneg ht'.1 (by unfold a at *; linarith [ht'.2])) (exp_pos _).le
      exact hz.ge.trans (hm (left_mem_Icc.mpr (h.trans ha)) ⟨h,ha⟩ h)
    have hm : AntitoneOn f (Ici a) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hc.continuousOn
        (fun t _ => (hd t).hasDerivWithinAt)
      intro t ht
      have ht' : a ≤ t := interior_subset ht
      unfold a at ht'
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by linarith) (by linarith)) (exp_pos _).le
    exact hu.trans (hm ha (ha.trans hx) hx)
  unfold f at he
  rwa [exp_neg,←div_eq_mul_inv,one_le_div (exp_pos _)] at he

def shiftBound (x : ℝ) := 0.011 * exp (0.011/2) * slopeCap 0.375 x
theorem J_nonneg (x : ℝ) : 0 ≤ shiftBound x :=
  mul_nonneg (by positivity) (slopeCap_nonneg (by norm_num) _)

theorem J_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 5) (hy' : y ≤ 5)
    (hd : x+y ≤ 6.40) : shiftBound x+shiftBound y ≤ 0.19 := by
  have ha : exp (0.375*5) ≤ 6.53 := by apply exp_upper <;> norm_num [trial]
  have hb : exp (0.375*1.40) ≤ 1.70 := by apply exp_upper <;> norm_num [trial]
  have hc : exp (0.011/2) ≤ 1.006 := by apply exp_upper <;> norm_num [trial]
  have he : exp (0.375*x)+exp (0.375*y) ≤ 6.53+1.70 := by
    have hxa := exp_le_exp.mpr (show 0.375*x ≤ 0.375*5 by linarith)
    have hya := exp_le_exp.mpr (show 0.375*y ≤ 0.375*5 by linarith)
    have hf := mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hya)
    have hh : exp (0.375*x)*exp (0.375*y) ≤ exp (0.375*5)*exp (0.375*1.40) := by
      rw [←exp_add,←exp_add]; exact exp_le_exp.mpr (by linarith)
    apply le_of_mul_le_mul_left _ (exp_pos (0.375*5))
    linarith only [hf,hh,mul_le_mul_of_nonneg_left (add_le_add ha hb) (exp_pos (0.375*5)).le]
  have hs : slopeCap 0.375 x+slopeCap 0.375 y ≤ 17 := by
    unfold slopeCap
    rw [max_eq_left hx,max_eq_left hy]
    ring_nf at he ⊢
    linarith only [he]
  unfold shiftBound
  rw [←mul_add]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (by linarith)

theorem spare {d : ℝ} (hd : 2.45 ≤ d) (hu : d ≤ 3.20) :
    0.78*d^2*0.011+1000*exp (-4.375*d) ≤ 0.09 ∧
    0.78*d^2*0.011+1*exp (-3.225*d) ≤ 0.09 := by
  let t := (d-2.45)/0.75
  have ht : 0 ≤ t := by unfold t; ring_nf; linarith
  have ht' : t ≤ 1 := by unfold t; ring_nf; linarith
  have hs : d^2 ≤ (1-t)*2.45^2+t*3.20^2 := by
    unfold t; ring_nf
    linarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu)]
  have ha : exp (-4.375*2.45) ≤ 0.000024 := by apply exp_upper <;> norm_num [trial]
  have hb : exp (-4.375*3.20) ≤ 0.000001 := by apply exp_upper <;> norm_num [trial]
  have hc : exp (-3.225*2.45) ≤ 0.0004 := by apply exp_upper <;> norm_num [trial]
  have he : exp (-3.225*3.20) ≤ 0.00004 := by apply exp_upper <;> norm_num [trial]
  have hi := chord ht ht' ha hb
  have hj := chord ht ht' hc he
  rw [show (1-t)*(-4.375*2.45)+t*(-4.375*3.20) = -4.375*d by unfold t; ring] at hi
  rw [show (1-t)*(-3.225*2.45)+t*(-3.225*3.20) = -3.225*d by unfold t; ring] at hj
  constructor <;> linarith only [hs,hi,hj,ht,ht']

#print axioms spare
#print axioms J_sum
end AppendixE.Space
