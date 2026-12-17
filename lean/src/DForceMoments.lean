import DForceSource

/-! A shift of the Gaussian tail controls the quadratic overshoot by the
second excess moment at the original threshold. -/
noncomputable section
namespace AppendixD.Force
open MeasureTheory Set Real Bayes NormalTail
set_option maxHeartbeats 1400000

def excessBound (x : ℝ) := 3/x+2*x/(x^2+5)

theorem first_bound {x : ℝ} (hx : 0 < x) :
    5*(φ x-x*Q x) ≤ excessBound x*Q x := by
  unfold excessBound
  field_simp
  linarith only [(two_mills hx).1]

theorem tail_mean {x : ℝ} (hx : 0 < x) :
    (∫ t, t-5*x ∂right (5*x)) ≤ excessBound x*Q x := by
  rw [tail_int]
  have h (t : ℝ) : (5*t-5*x)*φ t = 5*raw 1 t - 5*x*φ t := by unfold raw; ring
  simp_rw [h]
  rw [integral_sub ((int_raw 1).const_mul 5).integrableOn (int_phi.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,(moments x).1]
  change 5*φ x-5*x*Q x ≤ _
  linarith only [first_bound hx]

theorem second_moment (x : ℝ) :
    IntegrableOn (fun z => (z-x)^2*φ z) (Ici x) ∧
    (∫ z in Ici x, (z-x)^2*φ z) = (1+x^2)*Q x - x*φ x := by
  have h : (fun z => (z-x)^2*φ z) = fun z => (raw 2 z - 2*x*raw 1 z) + x^2*φ z := by
    funext z
    unfold raw
    ring
  rw [h]
  have h₁ : IntegrableOn (fun z => raw 2 z - 2*x*raw 1 z) (Ici x) :=
    ((int_raw 2).sub ((int_raw 1).const_mul _)).integrableOn
  refine ⟨h₁.add (int_phi.const_mul _).integrableOn,?_⟩
  rw [integral_add h₁ (int_phi.const_mul _).integrableOn,
    integral_sub (int_raw 2).integrableOn ((int_raw 1).const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,(moments x).2.1,(moments x).1]
  unfold Q
  ring

theorem second_bound {x : ℝ} (hx : 0 < x) :
    (1+x^2)*Q x - x*φ x ≤ 2/x^2 * Q x := by
  have hh : (1+x^2)*Q x-x*φ x ≤ 2/(x^2+2)*Q x := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (two_mills hx).2 hx.le]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) (Q_pos hx).le)

theorem translate {x r : ℝ} (hr : 0 ≤ r) :
    (∫ t in Ici x, max (5*t-(5*x+5*r)) 0 ^ 2 * φ t) =
    ∫ z in Ici x, 25*(z-x)^2*φ (r+z) := by
  have hs : Ici (x+r) = (fun z => r+z) '' Ici x := by
    ext t
    simp only [mem_Ici,mem_image]
    constructor
    · intro h; exact ⟨t-r,by linarith,by ring⟩
    rintro ⟨z,hz,rfl⟩
    linarith
  have h : Ici (x+r) ⊆ Ici x := Ici_subset_Ici.mpr (by linarith)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ici (x+r))
    (μ:=volume.restrict (Ici x)) (f:=fun t => max (5*t-(5*x+5*r)) 0 ^ 2 * φ t) (by
      intro t ht
      simp only [mem_Ici,not_le] at ht
      rw [max_eq_right (by linarith)]
      ring),Measure.restrict_restrict measurableSet_Ici,inter_eq_self_of_subset_left h,
      change_shift measurableSet_Ici r hs]
  apply setIntegral_congr_fun measurableSet_Ici
  intro z hz
  change x ≤ z at hz
  dsimp only
  rw [max_eq_left (by linarith : 0 ≤ 5*(r+z)-(5*x+5*r))]
  ring

theorem tail_overshoot {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    (∫ t, max (t-(5*x+w)) 0 ^ 2 ∂right (5*x)) ≤
      50*exp (-x*w/5)/x^2*Q x := by
  rw [tail_int]
  have he := translate (x:=x) (r:=w/5) (by positivity)
  rw [show 5*(w/5) = w by ring] at he
  rw [he]
  have hh := (second_moment x).1.const_mul (25*exp (-x*w/5))
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun z => mul_nonneg (by positivity) (phi_pos _).le)
    hh ?_).trans ?_
  swap
  · rw [integral_const_mul,(second_moment x).2]
    exact (mul_le_mul_of_nonneg_left (second_bound hx)
      (show 0 ≤ 25*exp (-x*w/5) by positivity)).trans (le_of_eq (by ring))
  refine (ae_restrict_mem measurableSet_Ici).mono fun z hz => ?_
  change x ≤ z at hz
  have hφ : φ (w/5+z) ≤ exp (-x*w/5)*φ z := by
    unfold φ
    rw [mul_left_comm (exp _),← exp_add]
    apply mul_le_mul_of_nonneg_left _ c_bounds.1.le
    rw [exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) hw.le]
  linarith only [mul_le_mul_of_nonneg_left hφ (show 0 ≤ 25*(z-x)^2 by positivity)]

end AppendixD.Force
