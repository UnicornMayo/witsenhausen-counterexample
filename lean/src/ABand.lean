import ARisk
import AIntegrate
import TiltTerms

/-! Translated Gaussian losses control the risk of the same estimator
at two actions. The sign of the displacement may be chosen freely. -/
noncomputable section
namespace AppendixA
open MeasureTheory Real AppendixC.Source
set_option maxHeartbeats 1600000

def charge (b t y : ℝ) := (U t y)^2 / denom mask b t y * phi y

theorem shift_density (t y : ℝ) : phi (y-t) = exp (t*y-t^2/2)*phi y := by
  unfold phi
  rw [← mul_div_assoc,← Real.exp_add,show t*y-t^2/2 + -y^2/2 = -(y-t)^2/2 by ring]

theorem reflect_loss {b t : ℝ} (hh : Integrable (charge b |t|) volume)
    (hp : ∀ y, 0 < denom mask b |t| y) :
    (∀ y, 0 < denom mask b t y) ∧ Integrable (charge b t) volume ∧
      loss mask b t = loss mask b |t| := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht] at *
    exact ⟨hp,hh,rfl⟩
  rw [abs_of_nonpos ht] at *
  have he (y : ℝ) : denom mask b t y = denom mask b (-t) (-y) := by
    simp [denom,mask]
  have hc : charge b t = fun y => charge b (-t) (-y) := by
    funext y
    unfold charge
    rw [he]
    simp [U,phi]
  refine ⟨fun y => by rw [he]; exact hp _,hc.symm ▸ hh.comp_neg,?_⟩
  change (∫ y, charge b t y) = (∫ y, charge b (-t) y)
  rw [hc,integral_neg_eq_self]

theorem square_bound {h u x : ℝ} (hh : 0 < h) (t : ℝ) :
    0 ≤ h*x^2 - 2*t*u*x + t^2*(u^2/h) := by
  apply nonneg_of_mul_nonneg_left _ hh
  field_simp
  linarith only [sq_nonneg (h*x-t*u)]

theorem pointwise (g : ℝ → ℝ) (z t b y : ℝ) (hp : 0 < denom mask b t y) :
    b*markAt g z y + t^2*(phi (y-t)-charge b t y) ≤
      riskAt g (z+t) (y-t)-t*slopeAt g z y := by
  have he : err g (z+t) (y-t) = err g z y - t := by
    unfold err
    rw [show z+t+(y-t)=z+y by ring]; ring
  have hs := mul_nonneg (square_bound (u:=U t y) (x:=err g z y) hp t) (phi_pos y).le
  unfold riskAt slopeAt markAt charge
  rw [he,shift_density,riskAt]
  have hd : denom mask b t y = U t y+1-t*y-b*mask y := by unfold U denom; ring
  rw [hd] at hs ⊢
  rw [show exp (t*y-t^2/2) = U t y + 1 by unfold U; ring]
  linarith only [hs]

theorem Estimator.band {g : ℝ → ℝ} (hg : Estimator g) (z t b : ℝ)
    (hp : ∀ y, 0 < denom mask b t y) (hi : Integrable (charge b t) volume) :
    b*mark g z + t^2*(1-loss mask b t) ≤ risk g (z+t)-t*slope g z := by
  have ia := (hg.int_mark z).const_mul b
  have ib := ((Tail.int_phi.comp_sub_right t).sub hi).const_mul (t^2)
  have ic := (hg.int_risk (z+t)).comp_sub_right t
  have id := (hg.int_slope z).const_mul t
  have h := integral_mono (ia.add ib) (ic.sub id) (fun y => pointwise g z t b y (hp y))
  simp only [Pi.add_apply,Pi.sub_apply] at h ib
  rw [integral_add ia ib,integral_sub ic id,integral_const_mul,integral_const_mul,
    integral_sub (Tail.int_phi.comp_sub_right t) hi,
    integral_sub_right_eq_self phi,phi_integral,integral_sub_right_eq_self,
    integral_const_mul] at h
  exact h

theorem Estimator.type1_price {g : ℝ → ℝ} (hg : Estimator g) {z s : ℝ}
    (hh : |s-z| ≤ 0.46)
    (hl : ∀ t : ℝ, 0 < t → t ≤ 0.46 →
       Integrable (charge (coeff t) t) volume ∧ loss mask (coeff t) t ≤ 0.52*t) :
    WA |s-z| (mark g z) ≤ risk g s - slope g z*(s-z) + (1/25)*|s-z|^2 := by
  by_cases he : s=z
  · subst s
    simpa [WA] using hg.mark_le_risk z
  have ht := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨hi,hb⟩ := hl _ ht hh
  obtain ⟨hp,hi',eq⟩ := reflect_loss hi (positive_denom ht hh)
  have h := hg.band z (s-z) (coeff |s-z|) hp hi'
  rw [eq,show z+(s-z)=s by ring,← sq_abs (s-z)] at h
  unfold coeff at h hb
  unfold WA
  linarith only [h,mul_le_mul_of_nonneg_left hb (sq_nonneg |s-z|),sq_nonneg |s-z|]

#print axioms Estimator.band
#print axioms Estimator.type1_price
end AppendixA
