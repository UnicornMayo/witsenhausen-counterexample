import EEndOverlap

/-! On the outgoing side of a reference edge the overlap places more
weight on the point to the right of the midpoint. This permits joint
bounds for all three price coefficients. -/
noncomputable section
namespace AppendixE.End.Heat.Out
open MeasureTheory Real Set AppendixA AppendixE.End.Ref.Overlap
set_option maxHeartbeats 2000000
variable {x d L : ℝ}

theorem ordered (hd : 0 < d) (hl : 0 ≤ L) (hx : d/2 ≤ x) :
    w d L (d-x) ≤ w d L x := by
  have hs := symmetry hd (-L) x
  rw [neg_neg] at hs
  rw [hs,w,w,ratio,ratio,mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : 1 ≤ exp L := one_le_exp_iff.mpr hl
  have h₂ : exp (-(d*(x-d/2))) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le (sub_nonneg.mpr hx)))
  rw [sub_eq_add_neg,exp_add,sub_eq_add_neg (-L),exp_add,exp_neg L]
  field_simp
  rw [show d*(x*2-d)/2=d*(x-d/2) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]) (phi_pos _).le

theorem mirror_int (f : ℝ → ℝ) (d : ℝ) : (∫ x, f (d-x)) = (∫ x, f x) := by
  rw [←integral_add_left_eq_self f d,←integral_neg_eq_self (fun x => f (d+x))]
  simp only [sub_eq_add_neg]

theorem estimate {p : ℝ → ℝ} {m : ℝ} (hd : 0 < d) (hl : 0 ≤ L)
    (hi : Integrable (fun x => p x*w d L x) volume)
    (hm : ∀ x, d/2 ≤ x → p x ≤ m ∧ p x+p (d-x) ≤ 2*m) :
    (∫ x, p x*w d L x) ≤ m*∫ x, w d L x := by
  let g (x : ℝ) := (p x-m)*w d L x
  have hi' : Integrable g volume := by
    unfold g
    simp_rw [sub_mul]
    exact hi.sub ((int_w _ _).const_mul _)
  have hh (x : ℝ) (hx : d/2 ≤ x) : g x+g (d-x) ≤ 0 := by
    have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm x hx).1)
      (sub_nonneg.mpr (ordered hd hl hx))
    have h₂ := mul_le_mul_of_nonneg_right (hm x hx).2 (wpos d L (d-x)).le
    unfold g
    linarith only [h₁,h₂]
  have ht (x : ℝ) : g x+g (d-x) ≤ 0 := by
    rcases _root_.le_total (d/2) x with hx|hx
    · exact hh x hx
    simpa only [sub_sub_cancel,add_comm] using hh (d-x) (by linarith)
  have hj : Integrable (fun x => g (d-x)) volume := (hi'.comp_add_left d).comp_neg
  have hs : (∫ x, g x+g (d-x)) ≤ 0 := integral_nonpos ht
  rw [integral_add hi' hj,mirror_int] at hs
  have hj' : (∫ x, g x) ≤ 0 := by linarith
  unfold g at hj'
  simp_rw [sub_mul] at hj'
  rw [integral_sub hi ((int_w _ _).const_mul _),integral_const_mul] at hj'
  exact sub_nonpos.mp hj'

theorem two (ha : 6.5 ≤ d) (hu : d ≤ 8.02) (x : ℝ) (hx : d/2 ≤ x) :
    p₂ d x ≤ 0.126*d^3 ∧ p₂ d x+p₂ d (d-x) ≤ 2*(0.126*d^3) := by
  have hp : 0 ≤ d := by linarith
  unfold p₂
  constructor
  · linarith only [mul_nonneg (show 0 ≤ x+d/3 by linarith) (sq_nonneg (x-2*d/3)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 2) hp,hx,hp]
  linarith only [mul_nonneg hp (sq_nonneg (x-d/2)),pow_nonneg hp 3,hp]

theorem three (ha : 6.5 ≤ d) (hu : d ≤ 8.02) (x : ℝ) (hx : d/2 ≤ x) :
    p₃ d x ≤ 0.076*d^4 ∧ p₃ d x+p₃ d (d-x) ≤ 2*(0.076*d^4) := by
  have hp : 0 ≤ d := by linarith
  unfold p₃
  constructor
  · have h₁ : 0 ≤ (x^2+d*x/2+3*d^2/16)-0.68*d^2 := by
      linarith only [pow_le_pow_left₀ (by positivity) hx 2,mul_le_mul_of_nonneg_left hx hp,sq_nonneg d]
    have h₂ := mul_nonneg h₁ (sq_nonneg (x-0.75*d))
    have h₃ := mul_nonneg (show 0 ≤ 3-0.046*d^2 by
      linarith [pow_le_pow_left₀ hp hu 2]) (mul_nonneg hp (show 0 ≤ x by linarith))
    linarith only [h₂,h₃,sq_nonneg (d*(x-(487/680)*d)),pow_le_pow_left₀ (by norm_num) ha 4]
  linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 1) 4,
    sq_nonneg ((x-d/2)^2),pow_le_pow_left₀ (by norm_num) ha 2,pow_nonneg hp 4]

#print axioms estimate
#print axioms three
end AppendixE.End.Heat.Out
