import BControl
noncomputable section
namespace AppendixD.Tilt
open Real Set
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
def P6 (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720
private theorem diff6 (x : ℝ) : HasDerivAt (fun x => P6 x * exp (-x))
    (-(x^6)/720 * exp (-x)) x := by
  have v := hasDerivAt_id' x
  exact (((((((v.const_add 1).add ( (v.pow 2).div_const 2 )).add ( (v.pow 3).div_const 6 )).add ( (v.pow 4).div_const 24 )).add ( (v.pow 5).div_const 120 )).add ( (v.pow 6).div_const 720 )).mul v.neg.exp).congr_deriv
    (by simp only [Pi.add_apply,Pi.pow_apply,Pi.neg_apply]; ring)

def P7 (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720+x^7/5040
private theorem diff7 (x : ℝ) : HasDerivAt (fun x => P7 x * exp (-x))
    (-(x^7)/5040 * exp (-x)) x := by
  have v := hasDerivAt_id' x
  exact ((((((((v.const_add 1).add ( (v.pow 2).div_const 2 )).add ( (v.pow 3).div_const 6 )).add ( (v.pow 4).div_const 24 )).add ( (v.pow 5).div_const 120 )).add ( (v.pow 6).div_const 720 )).add ( (v.pow 7).div_const 5040 )).mul v.neg.exp).congr_deriv
    (by simp only [Pi.add_apply,Pi.pow_apply,Pi.neg_apply]; ring)

def P9 (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720+x^7/5040+x^8/40320+x^9/197568
private theorem diff9 (x : ℝ) : HasDerivAt (fun x => P9 x * exp (-x))
    (x^8*(4.1-x)/197568 * exp (-x)) x := by
  have v := hasDerivAt_id' x
  exact ((((((((((v.const_add 1).add ( (v.pow 2).div_const 2 )).add ( (v.pow 3).div_const 6 )).add ( (v.pow 4).div_const 24 )).add ( (v.pow 5).div_const 120 )).add ( (v.pow 6).div_const 720 )).add ( (v.pow 7).div_const 5040 )).add ( (v.pow 8).div_const 40320 )).add ( (v.pow 9).div_const 197568 )).mul v.neg.exp).congr_deriv
    (by simp only [Pi.add_apply,Pi.pow_apply,Pi.neg_apply]; ring)

theorem lower (x : ℝ) : P7 x ≤ exp x := by
  have hf : P7 x * exp (-x) ≤ P7 0 * exp (-0) := by
    rcases le_total x 0 with h|h
    · have hm : MonotoneOn (fun z => P7 z * exp (-z)) (Icc x 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun y _ => (diff7 y).continuousAt.continuousWithinAt
        · exact fun y _ => (diff7 y).differentiableAt.differentiableWithinAt
        intro y hy
        rw [(diff7 y).deriv]
        exact mul_nonneg (div_nonneg (neg_nonneg.mpr
          ((show Odd 7 by decide).pow_nonpos (mem_Icc.mp (interior_subset hy)).2))
            (by norm_num)) (exp_pos _).le
      exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    have hm : AntitoneOn (fun z => P7 z * exp (-z)) (Icc 0 x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun y _ => (diff7 y).continuousAt.continuousWithinAt
      · exact fun y _ => (diff7 y).differentiableAt.differentiableWithinAt
      intro y hy
      have hy' := (mem_Icc.mp (interior_subset hy)).1
      rw [(diff7 y).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by simp; positivity) (by norm_num)) (exp_pos _).le
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hf
  simpa [P7] using hf

theorem upper_neg {x : ℝ} (hx : x ≤ 0) : exp x ≤ P6 x := by
  have hm : Antitone (fun z => P6 z * exp (-z)) := by
    apply antitone_of_deriv_nonpos (fun y => (diff6 y).differentiableAt)
    intro y
    rw [(diff6 y).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by simp; positivity) (by norm_num)) (exp_pos _).le
  have h : P6 0 * exp (-0) ≤ P6 x * exp (-x) := hm hx
  rw [exp_neg x,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at h
  simpa [P6] using h

theorem upper_pos {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 4.1) :
    exp x ≤ P6 x+2*x^7/5040 := by
  have hm : MonotoneOn (fun z => P9 z * exp (-z)) (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun y _ => (diff9 y).continuousAt.continuousWithinAt
    · exact fun y _ => (diff9 y).differentiableAt.differentiableWithinAt
    intro y hy
    rw [(diff9 y).deriv]
    have h := sub_nonneg.mpr ((mem_Icc.mp (interior_subset hy)).2.trans hu)
    positivity
  have h : P9 0 * exp (-0) ≤ P9 x * exp (-x) :=
    hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  rw [exp_neg x,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at h
  have he : exp x ≤ P9 x := by simpa [P9] using h
  unfold P6 P9 at *
  have hq : 0 ≤ 1/5040-x/40320-x^2/197568 := by
    linarith only [hu,pow_le_pow_left₀ hx hu 2]
  linarith only [he,mul_nonneg (pow_nonneg hx 7) hq]

theorem upper {x : ℝ} (hu : x ≤ 4.1) : exp x ≤ P6 x+2*(max x 0)^7/5040 := by
  rcases le_total x 0 with h|h
  · simpa [max_eq_right h] using upper_neg h
  rw [max_eq_left h]
  exact upper_pos h hu
#print axioms lower
#print axioms upper
end AppendixD.Tilt
