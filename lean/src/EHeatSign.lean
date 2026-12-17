import EHeatScore
import ECoL2
import ECoR2
import ECoL3
import ECoR3

/-! Uniform sign for both orientations down to spacing 5.8 and
a switch at least 2.2 from each site. -/
noncomputable section
namespace AppendixE.Barrier
open Real MeasureTheory Set Filter Topology AppendixA End.Heat
set_option maxHeartbeats 4800000
set_option maxRecDepth 8500

structure Tests (d : ℝ) (p : ℝ → ℝ) (A B C D E F : ℝ) : Prop where
  left (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Q A B C x
  lower (x a : ℝ) (hx : 0 ≤ x) (ha : d*(x-0.45) ≤ a) :
    Q' A B C x - (d*exp a/(1+exp a)+x-2.65)*Q A B C x ≤ p (2.65-x)
  middle (x : ℝ) (hl : 2.65 ≤ x) (hr : x ≤ d-2.65) : 0 ≤ p x
  right (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Q D E F x
  upper (x a : ℝ) (hx : 0 ≤ x) (ha : d*(x-0.45) ≤ a) :
    Q' D E F x - (d*exp a/(1+exp a)+x-2.65)*Q D E F x ≤ p (d-2.65+x)

variable {d L A B C D E F : ℝ} {p : ℝ → ℝ}

theorem Tests.left_int (hp : Tests d p A B C D E F)
    (hi : Integrable (fun y => p y * w d L y) volume) (_hd : 5.8 ≤ d)
    (hl : d*(2.2-d/2) ≤ L) (a : ℝ) (ha : a ≤ 2.65) :
    0 ≤ ∫ y in a..2.65, p y * w d L y := by
  let U (y : ℝ) := -(Q A B C (2.65-y) * w d L y)
  let U' (y : ℝ) := (Q' A B C (2.65-y) - End.Heat.score d L y * Q A B C (2.65-y))*w d L y
  have hdU (y : ℝ) : HasDerivAt U (U' y) y := by
    refine ((((dQ A B C _).comp y ((hasDerivAt_id' y).const_sub 2.65)).mul (dw d L y)).neg).congr_deriv ?_
    simp only [U',Function.comp_apply]
    ring
  apply le_trans _ (intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ha
    (fun y _ => (hdU y).continuousAt.continuousWithinAt)
    (fun y _ => (hdU y).hasDerivWithinAt) hi.integrableOn ?_)
  · have hm := mul_nonneg (hp.left (2.65-a) (by linarith)) (wpos d L a).le
    simp only [U,sub_self,show Q A B C 0 = 0 by simp [Q]]
    linarith
  intro y hy
  have hu := hp.lower (2.65-y) (L-d*(y-d/2)) (by linarith [hy.2]) (by linarith)
  rw [show 2.65-(2.65-y)=y by ring] at hu
  unfold U' End.Heat.score ratio
  apply mul_le_mul_of_nonneg_right _ (wpos _ _ _).le
  linarith only [hu]

theorem Tests.right_int (hp : Tests d p A B C D E F)
    (hi : Integrable (fun y => p y * w d L y) volume) (_hd : 5.8 ≤ d)
    (hl : L ≤ d*(d/2-2.2)) (b : ℝ) (hb : d-2.65 ≤ b) :
    0 ≤ ∫ y in d-2.65..b, p y * w d L y := by
  let U (y : ℝ) := Q D E F (y-(d-2.65)) * w d L y
  let U' (y : ℝ) := (Q' D E F (y-(d-2.65)) + End.Heat.score d L y * Q D E F (y-(d-2.65)))*w d L y
  have hdU (y : ℝ) : HasDerivAt U (U' y) y := by
    refine (((dQ D E F _).comp y ((hasDerivAt_id' y).sub_const (d-2.65))).mul (dw d L y)).congr_deriv ?_
    simp only [U',Function.comp_apply]
    ring
  apply le_trans _ (intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hb
    (fun y _ => (hdU y).continuousAt.continuousWithinAt)
    (fun y _ => (hdU y).hasDerivWithinAt) hi.integrableOn ?_)
  · have hm := mul_nonneg (hp.right (b-(d-2.65)) (by linarith)) (wpos d L b).le
    simp only [U,sub_self,show Q D E F 0 = 0 by simp [Q]]
    linarith
  intro y hy
  have hu := hp.upper (y-(d-2.65)) (-(L-d*(y-d/2))) (by linarith [hy.1]) (by linarith)
  rw [show d-2.65+(y-(d-2.65))=y by ring] at hu
  have he : End.Heat.score d L y =
      -(d*exp (-(L-d*(y-d/2)))/(1+exp (-(L-d*(y-d/2)))) + (y-(d-2.65))-2.65) := by
    rw [End.Heat.score,ratio,exp_neg]
    field_simp
    ring
  unfold U'
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (wpos _ _ _).le
  linarith only [hu]

theorem Tests.nonneg (hp : Tests d p A B C D E F)
    (hi : Integrable (fun y => p y * w d L y) volume) (hd : 5.8 ≤ d)
    (hl : |L| ≤ d*(d/2-2.2)) :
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


private theorem central (hd : 5.8 ≤ d) {x : ℝ} (hl : 2.65 ≤ x) (hr : x ≤ d-2.65) :
    0 ≤ p₂ d x ∧ 0 ≤ p₃ d x := by
  have h : 1.42*d ≤ (d-x)*x := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),hd]
  have hp : 0 < d := by linarith
  have hx : 0 < x := by linarith
  unfold p₂ p₃
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h hx.le,
      mul_le_mul_of_nonneg_left hl hp.le,hr,hp]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x),
    mul_le_mul_of_nonneg_left hl (mul_pos hp hx).le,mul_pos hp hx]


theorem test2 (hd : 5.8 ≤ d) (hu : d ≤ 8.26) :
    Tests d (p₂ d) 9 (-8) 2.3 12 (-7.5) 1.6 := by
  have hl (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Q 9 (-8) 2.3 x := by
    unfold Q
    exact mul_nonneg hx (by linarith only [sq_nonneg (x-(8/(2*2.3)))])
  have hr (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Q 12 (-7.5) 1.6 x := by
    unfold Q
    exact mul_nonneg hx (by linarith only [sq_nonneg (x-(7.5/(2*1.6)))])
  exact ⟨hl,fun x _ hx ha => score L2_early L2_late hd hu hx ha (hl x hx),
    fun _ hl hr => (central hd hl hr).1,hr,
    fun x _ hx ha => score R2_early R2_late hd hu hx ha (hr x hx)⟩

theorem test3 (hd : 5.8 ≤ d) (hu : d ≤ 8.26) :
    Tests d (p₃ d) 8.9 (-9.1) 2.94 24 (-4.8) 2.7 := by
  have hl (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Q 8.9 (-9.1) 2.94 x := by
    unfold Q
    exact mul_nonneg hx (by linarith only [sq_nonneg (x-(9.1/(2*2.94)))])
  have hr (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Q 24 (-4.8) 2.7 x := by
    unfold Q
    exact mul_nonneg hx (by linarith only [sq_nonneg (x-(4.8/(2*2.7)))])
  exact ⟨hl,fun x _ hx ha => score L3_early L3_late hd hu hx ha (hl x hx),
    fun _ hl hr => (central hd hl hr).2,hr,
    fun x _ hx ha => score R3_early R3_late hd hu hx ha (hr x hx)⟩

theorem signs (hd : 5.8 ≤ d) (hu : d ≤ 8.26)
    (hl : |L| ≤ d*(d/2-2.2)) : 0 ≤ alpha d L ∧ 0 ≤ beta d L := by
  have hp : 0 < d := by linarith
  exact ⟨mul_nonneg (by positivity) ((test2 hd hu).nonneg (int₂ d L) hd hl),
    mul_nonneg (by positivity) ((test3 hd hu).nonneg (int₃ d L) hd hl)⟩

#print axioms signs
end AppendixE.Barrier
