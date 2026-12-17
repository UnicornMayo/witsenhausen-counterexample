import EEndHeatPolynomial
import EEndHeatBase

/-! A direct heat coefficient proof for the reference groups. The
logarithmic derivative of the weight on each side suffices. -/
noncomputable section
namespace AppendixE.End.Heat
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 1600000

def alpha (d L : ℝ) := d/2 * ∫ y, p₂ d y * w d L y
def beta (d L : ℝ) := d/6 * ∫ y, p₃ d y * w d L y

theorem int₂ (d L : ℝ) : Integrable (fun y => p₂ d y * w d L y) volume := by
  convert int_poly d L (-d) (-1) d (-1) 0 using 1
  funext x
  unfold p₂ Free.quartic
  ring

theorem int₃ (d L : ℝ) : Integrable (fun y => p₃ d y * w d L y) volume := by
  convert int_poly d L 3 (-3*d) 0 d (-1) using 1
  funext x
  unfold p₃ Free.quartic
  ring

theorem dQ (A B C x : ℝ) : HasDerivAt (Q A B C) (Q' A B C x) x := by
  have h := hasDerivAt_id' x
  refine (h.mul (((h.const_mul B).const_add A).add ((h.pow 2).const_mul C))).congr_deriv ?_
  unfold Q'
  simp only [Pi.add_apply,Pi.pow_apply]
  ring

variable {d L A B C D E F : ℝ} {p : ℝ → ℝ}

theorem Valid.left_int (hp : Valid d p A B C D E F)
    (hi : Integrable (fun y => p y * w d L y) volume) (hd : 6.48 ≤ d)
    (hl : d*(2.65-d/2) ≤ L) (a : ℝ) (ha : a ≤ 2.65) :
    0 ≤ ∫ y in a..2.65, p y * w d L y := by
  let U (y : ℝ) := -(Q A B C (2.65-y) * w d L y)
  let U' (y : ℝ) := (Q' A B C (2.65-y) - score d L y * Q A B C (2.65-y))*w d L y
  have hdU (y : ℝ) : HasDerivAt U (U' y) y := by
    refine ((((dQ A B C _).comp y ((hasDerivAt_id' y).const_sub 2.65)).mul (dw d L y)).neg).congr_deriv ?_
    simp only [U',Function.comp_apply]
    ring
  apply le_trans _ (intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ha
    (fun y _ => (hdU y).continuousAt.continuousWithinAt)
    (fun y _ => (hdU y).hasDerivWithinAt) hi.integrableOn ?_)
  · have hm := mul_nonneg (hp.left (2.65-a) (by linarith)).1 (wpos d L a).le
    simp only [U,sub_self,show Q A B C 0 = 0 by simp [Q]]
    linarith
  intro y hy
  have hs := score_left (by linarith : 0 ≤ d)
    (show d*(y-d/2) ≤ L by nlinarith [hy.2])
  obtain ⟨hn,hu⟩ := hp.left (2.65-y) (by linarith [hy.2])
  rw [show 2.65-(2.65-y) = y by ring] at hu
  unfold U'
  apply mul_le_mul_of_nonneg_right _ (wpos _ _ _).le
  unfold cert at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hs hn]

theorem Valid.right_int (hp : Valid d p A B C D E F)
    (hi : Integrable (fun y => p y * w d L y) volume) (hd : 6.48 ≤ d)
    (hl : L ≤ d*(d/2-2.65)) (b : ℝ) (hb : d-2.65 ≤ b) :
    0 ≤ ∫ y in d-2.65..b, p y * w d L y := by
  let U (y : ℝ) := Q D E F (y-(d-2.65)) * w d L y
  let U' (y : ℝ) := (Q' D E F (y-(d-2.65)) + score d L y * Q D E F (y-(d-2.65)))*w d L y
  have hdU (y : ℝ) : HasDerivAt U (U' y) y := by
    refine (((dQ D E F _).comp y ((hasDerivAt_id' y).sub_const (d-2.65))).mul (dw d L y)).congr_deriv ?_
    simp only [U',Function.comp_apply]
    ring
  apply le_trans _ (intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hb
    (fun y _ => (hdU y).continuousAt.continuousWithinAt)
    (fun y _ => (hdU y).hasDerivWithinAt) hi.integrableOn ?_)
  · have hm := mul_nonneg (hp.right (b-(d-2.65)) (by linarith)).1 (wpos d L b).le
    simp only [U,sub_self,show Q D E F 0 = 0 by simp [Q]]
    linarith
  intro y hy
  have hs := score_right (by linarith : 0 ≤ d)
    (show L ≤ d*(y-d/2) by nlinarith [hy.1])
  obtain ⟨hn,hu⟩ := hp.right (y-(d-2.65)) (by linarith [hy.1])
  rw [show d-2.65+(y-(d-2.65)) = y by ring] at hu
  unfold U'
  apply mul_le_mul_of_nonneg_right _ (wpos _ _ _).le
  unfold cert at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hs hn]

theorem Valid.nonneg (hp : Valid d p A B C D E F)
    (hi : Integrable (fun y => p y * w d L y) volume) (hd : 6.48 ≤ d)
    (hl : |L| ≤ d*(d/2-2.65)) :
    0 ≤ ∫ y, p y * w d L y := by
  apply ge_of_tendsto (intervalIntegral_tendsto_integral hi
    (show Tendsto (fun x : ℝ => -x) atTop atBot from tendsto_neg_atTop_atBot) tendsto_id)
  filter_upwards [eventually_ge_atTop (d:ℝ)] with b hb
  simp only [id_eq]
  have int (a b : ℝ) : IntervalIntegrable (fun y => p y*w d L y) volume a b := hi.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (int (-b) 2.65) (int 2.65 b),
    ← intervalIntegral.integral_add_adjacent_intervals
    (int 2.65 (d-2.65)) (int (d-2.65) b)]
  refine add_nonneg (hp.left_int hi hd (by linarith [(abs_le.mp hl).1]) _ (by linarith))
    (add_nonneg ?_ (hp.right_int hi hd (abs_le.mp hl).2 _ (by linarith)))
  exact intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => mul_nonneg (hp.middle _ hx.1 hx.2) (wpos _ _ _).le)

theorem nonnegative (hd : 6.48 ≤ d) (hu : d ≤ 10)
    (hl : |L| ≤ d*(d/2-2.65)) :
    0 ≤ alpha d L ∧ 0 ≤ beta d L := by
  have hp : 0 < d := by linarith
  exact ⟨mul_nonneg (by positivity) ((two hd hu).nonneg (int₂ d L) hd hl),
    mul_nonneg (by positivity) ((three hd hu).nonneg (int₃ d L) hd hl)⟩

#print axioms nonnegative
end AppendixE.End.Heat
