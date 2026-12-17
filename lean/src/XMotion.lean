import XVariation
import EEndHessian

/-! The switch-motion model of Appendix E in mass coordinates.
The derivative of its potential is the physical switch location. -/
noncomputable section
namespace WitsExt.Motion
open Set AppendixE.End
set_option maxHeartbeats 1000000
variable {G γ : ℝ → ℝ}

def potential (G γ : ℝ → ℝ) (m : ℝ) : ℝ := D γ (quantile G m) 0

theorem potential_deriv (h : Cdf G γ) {m : ℝ} (hm : G (quantile G m)=m) :
    HasDerivAt (potential G γ) (quantile G m) m := by
  refine ((h.diffD 0 (quantile G m)).comp m (h.inv_deriv hm)).congr_deriv ?_
  have := h.pos (quantile G m)
  rw [sub_zero]
  field_simp

theorem potential_gradient (h : Cdf G γ) (x : ℝ) :
    HasGradientAt (potential G γ) x (G x) := by
  simpa only [h.inv] using (potential_deriv h (m:=G x) (by rw [h.inv])).hasGradientAt'

theorem div_eq (h : Cdf G γ) (x z : ℝ) :
    Variation.divergence (potential G γ) (G x) (G z) z = D γ x z := by
  unfold Variation.divergence potential
  rw [h.inv, h.inv, Real.inner_apply, h.addD 0 z x]
  ring

/-- The physical predictions are averaged before taking their masses. -/
theorem common_prediction {ι : Type*} [Fintype ι] (h : Cdf G γ) (w y : ι → ℝ) (x z : ℝ)
    (hz : (∑ i, w i) * z = ∑ i, w i * y i) :
    ∑ i, w i * D γ x (y i) =
      (∑ i, w i)*D γ x z + ∑ i, w i * D γ z (y i) := by
  simpa only [Function.comp_apply, div_eq h] using
    Variation.common_prediction (potential G γ) w (G ∘ y) y (G x) (G z) z
      (by simpa only [smul_eq_mul] using hz)

theorem D_nonneg (h : Cdf G γ) (x z : ℝ) : 0 ≤ D γ x z := by
  unfold D
  rcases le_total z x with hzx | hxz
  · exact intervalIntegral.integral_nonneg hzx fun y hy =>
      mul_nonneg (sub_nonneg.mpr hy.1) (h.pos y).le
  rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg hxz fun y hy =>
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (h.pos y).le)

def scaled (G γ : ℝ → ℝ) (r m : ℝ) : ℝ := r*potential G γ m

theorem scaled_div_eq (h : Cdf G γ) (r x z : ℝ) :
    Variation.divergence (scaled G γ r) (G x) (G z) (r*z) = r*D γ x z := by
  rw [← div_eq h]
  unfold Variation.divergence scaled
  rw [Real.inner_apply, Real.inner_apply]
  ring

theorem scaled_gradient (h : Cdf G γ) (r x : ℝ) :
    HasGradientAt (scaled G γ r) (r*x) (G x) :=
  ((potential_gradient h x).hasDerivAt'.const_mul r).hasGradientAt'

theorem model_eq (h : Cdf G γ) (r a g x : ℝ) :
    Variation.model (scaled G γ r) (G a) g (r*a) (G x) =
      g*(G x-G a)+r*D γ x a := by
  rw [Variation.model, Real.inner_apply, scaled_div_eq h]

variable {a x z g r l u C : ℝ}

theorem projection_remainder (h : Cdf G γ) (hr : 0 < r) (hx : x ∈ Icc l u)
    (hp : z = proj l u a g r) :
    g*(G z-G a) + r*D γ z a + r*D γ x z ≤ g*(G x-G a) + r*D γ x a := by
  subst z
  have hs := h.sign (proj_sign (a:=a) (g:=g) hr hx)
  rw [h.addD a (proj l u a g r) x]
  linarith only [hs]

/-- Constrained minimization of the Bregman model is ordinary projection
in state coordinates, even when the minimum is attained on an endpoint. -/
theorem projection_minimizes (h : Cdf G γ) (hr : 0 < r) (hl : l ≤ u)
    (hp : z = proj l u a g r) :
    IsMinOn (Variation.model (scaled G γ r) (G a) g (r*a)) (Icc (G l) (G u)) (G z) := by
  rw [isMinOn_iff]
  intro t ht
  obtain ⟨he,hx⟩ := h.has_mass (a:=l) (b:=u) (y:=t)
    (by rwa [uIcc_of_le (h.strict.monotone hl)])
  rw [uIcc_of_le hl] at hx
  rw [← he, model_eq h, model_eq h]
  exact (le_add_of_nonneg_right (mul_nonneg hr.le (D_nonneg h _ _))).trans
    (projection_remainder h hr hx hp)

/-- A first-order version of the switch-motion inequality. Convexity of the
difference suffices in place of differentiability away from the reference. -/
theorem switch_motion_of_convex_sub {J : ℝ → ℝ}
    (h : Cdf G γ) (hr : 0 < r) (ha : a ∈ Icc l u) (hx : x ∈ Icc l u)
    (hp : z = proj l u a g r) (hc : ConvexOn ℝ (Icc (G l) (G u)) (J-scaled G γ r))
    (hj : HasDerivAt J g (G a)) (hC : 0 ≤ C) (hi : Initial G a z C) :
    J (G a)-C*g^2/(2*r)+r*D γ x z ≤ J (G x) := by
  have hl := ha.1.trans ha.2
  have hz : z ∈ Icc l u := by rw [hp]; exact proj_mem hl
  have box {v : ℝ} (hv : v ∈ Icc l u) : G v ∈ Icc (G l) (G u) :=
    ⟨h.strict.monotone hv.1, h.strict.monotone hv.2⟩
  have hrem := Variation.remainder hc (box ha) (box hz) (box hx)
    hj.hasGradientAt'.hasFDerivAt.hasFDerivWithinAt (scaled_gradient h r a).hasFDerivAt.hasFDerivWithinAt
    (scaled_gradient h r z).hasFDerivAt.hasFDerivWithinAt (projection_minimizes h hr hl hp)
  rw [model_eq h, scaled_div_eq h] at hrem
  have hdeb := h.debit hr ha hz hp hC hi
  have he : D γ z z = 0 := by simp [D]
  rw [he] at hdeb
  linarith only [hrem,hdeb]

#print axioms potential_gradient
#print axioms div_eq
#print axioms common_prediction
#print axioms projection_minimizes
#print axioms switch_motion_of_convex_sub
end WitsExt.Motion
