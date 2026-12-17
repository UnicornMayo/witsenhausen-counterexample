import ABand
import ADeriv

/-! Appendix A, weighted risks. A translation of one Gaussian observation
gives a square completion for an arbitrary measurable weight. The hypothesis
on the denominator holds almost everywhere, and evenness is used only to
transfer a bound from positive to negative displacements. -/
noncomputable section
namespace WitsExt.Site
open MeasureTheory Real AppendixA Set Filter
set_option maxHeartbeats 2200000

variable {ρ g : ℝ → ℝ} {b u z : ℝ}

def weightedRisk (ρ g : ℝ → ℝ) (z : ℝ) := ∫ y, ρ y * riskAt g z y

def lossAt (ρ : ℝ → ℝ) (b u y : ℝ) := (U u y)^2/denom ρ b u y*phi y

def residualAt (ρ g : ℝ → ℝ) (z b u y : ℝ) :=
  denom ρ b u y * (err g z y - u*U u y/denom ρ b u y)^2 * phi y

theorem int_weight (hg : Estimator g) (hρ : Measurable ρ)
    (hr : ∀ y, ρ y ∈ Icc (0:ℝ) 1) (z : ℝ) :
    Integrable (fun y => ρ y * riskAt g z y) volume := by
  apply (hg.int_risk z).mono_nonneg
  · have hm := hg.measurable
    unfold riskAt err phi
    fun_prop
  · exact Eventually.of_forall fun y =>
      mul_nonneg (hr y).1 (mul_nonneg (sq_nonneg _) (phi_pos y).le)
  · exact Eventually.of_forall fun y =>
      mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (phi_pos y).le) (hr y).2

theorem weightedRisk_le (hg : Estimator g) (hρ : Measurable ρ)
    (hr : ∀ y, ρ y ∈ Icc (0:ℝ) 1) (z : ℝ) :
    weightedRisk ρ g z ≤ risk g z :=
  integral_mono (int_weight hg hρ hr z) (hg.int_risk z) fun y =>
    mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (phi_pos y).le) (hr y).2

private theorem complete (x t v h : ℝ) (hp : 0 < h) :
    h * (x-t*v/h)^2 = h*x^2 - 2*t*v*x + t^2*(v^2/h) := by
  field_simp
  ring

private theorem band_at (g : ℝ → ℝ) (z y : ℝ) (hp : 0 < denom ρ b u y) :
    residualAt ρ g z b u y =
      (riskAt g (z+u) (y-u) - u*slopeAt g z y) -
      (b*(ρ y*riskAt g z y) + u^2*(phi (y-u)-lossAt ρ b u y)) := by
  have herr : err g (z+u) (y-u) = err g z y - u := by
    unfold err
    rw [show z+u+(y-u)=z+y by ring]
    ring
  have hd : denom ρ b u y = U u y + 1 - u*y - b*ρ y := by unfold denom U; ring
  unfold residualAt riskAt slopeAt lossAt
  rw [complete _ _ _ _ hp,herr,shift_density,hd,
    show exp (u*y-u^2/2) = U u y + 1 by unfold U; ring]
  ring

/-- Equation (4.7) with a signed displacement and an arbitrary measurable
observation weight, before dropping the nonnegative square. -/
theorem pooled_band (hg : Estimator g) (hρ : Measurable ρ)
    (hr : ∀ y, ρ y ∈ Icc (0:ℝ) 1) (z : ℝ)
    (hp : ∀ᵐ y ∂volume, 0 < denom ρ b u y)
    (hi : Integrable (lossAt ρ b u) volume) :
    risk g (z+u) - u*deriv (risk g) z =
      b*weightedRisk ρ g z + u^2*(1-loss ρ b u) + ∫ y, residualAt ρ g z b u y := by
  have ia := (int_weight hg hρ hr z).const_mul b
  have ib := ((Tail.int_phi.comp_sub_right u).sub hi).const_mul (u^2)
  have ic := (hg.int_risk (z+u)).comp_sub_right u
  have id := (hg.int_slope z).const_mul u
  have hx : residualAt ρ g z b u =ᵐ[volume] fun y =>
      (riskAt g (z+u) (y-u) - u*slopeAt g z y) -
      (b*(ρ y*riskAt g z y) + u^2*(phi (y-u)-lossAt ρ b u y)) :=
    hp.mono fun y hy => band_at g z y hy
  simp only [Pi.sub_apply] at ib
  have hsub := integral_sub (ic.sub id) (ia.add ib)
  simp only [Pi.sub_apply,Pi.add_apply] at hsub
  rw [(hg.risk_diff z).deriv,integral_congr_ae hx,hsub]
  rw [integral_sub ic id,integral_add ia ib,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_sub (Tail.int_phi.comp_sub_right u) hi,
    integral_sub_right_eq_self phi,phi_integral,integral_sub_right_eq_self]
  unfold weightedRisk risk AppendixA.slope loss lossAt
  ring

theorem reflected (hs : Function.Even ρ)
    (hp : ∀ᵐ y ∂volume, 0 < denom ρ b |u| y)
    (hi : Integrable (lossAt ρ b |u|) volume) :
    (∀ᵐ y ∂volume, 0 < denom ρ b u y) ∧ Integrable (lossAt ρ b u) volume ∧
      loss ρ b u = loss ρ b |u| := by
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu] at *
    exact ⟨hp,hi,rfl⟩
  rw [abs_of_nonpos hu] at *
  have he (y : ℝ) : denom ρ b u y = denom ρ b (-u) (-y) := by
    simp [denom,hs y]
  have hq : lossAt ρ b u = fun y => lossAt ρ b (-u) (-y) := by
    funext y
    unfold lossAt
    rw [he]
    simp [U,phi]
  refine ⟨?_,hq.symm ▸ hi.comp_neg,?_⟩
  · exact ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hp).mono
      fun y hy => (he y).symm ▸ hy
  change (∫ y, lossAt ρ b u y) = ∫ y, lossAt ρ b (-u) y
  rw [hq,integral_neg_eq_self]

def weightedW (a : ℝ) (b J : ℝ → ℝ) (t ξ : ℝ) :=
  if t = 0 then ξ else b t * ξ + (1+a-J t)*t^2

/-- Only positive magnitudes require an integral test. -/
def LossBound (ρ b J : ℝ → ℝ) (T : ℝ) :=
  ∀ t, 0 < t → t ≤ T →
    (∀ᵐ y ∂volume, 0 < denom ρ (b t) t y) ∧
    Integrable (lossAt ρ (b t) t) volume ∧ loss ρ (b t) t ≤ J t

theorem weighted_price (hg : Estimator g) (hρ : Measurable ρ)
    (hr : ∀ y, ρ y ∈ Icc (0:ℝ) 1) (hs : Function.Even ρ)
    {b J : ℝ → ℝ} {T : ℝ} (hl : LossBound ρ b J T)
    (hu : |u| ≤ T) (z a : ℝ) :
    weightedW a b J |u| (weightedRisk ρ g z) ≤
      risk g (z+u) - u*deriv (risk g) z + a*u^2 := by
  by_cases hu0 : u = 0
  · subst u
    simpa [weightedW] using weightedRisk_le hg hρ hr z
  have ht := abs_pos.mpr hu0
  obtain ⟨hp,hi,hb⟩ := hl _ ht hu
  obtain ⟨hp',hi',eq⟩ := reflected hs hp hi
  have hn : 0 ≤ ∫ y, residualAt ρ g z (b |u|) u y := by
    apply integral_nonneg_of_ae
    exact hp'.mono fun y hy => mul_nonneg (mul_nonneg hy.le (sq_nonneg _)) (phi_pos y).le
  rw [weightedW,ite_eq_right ht.ne',pooled_band hg hρ hr z hp' hi',eq,sq_abs]
  linarith only [hn,mul_le_mul_of_nonneg_right hb (sq_nonneg u)]

#print axioms pooled_band
#print axioms reflected
#print axioms weighted_price
end WitsExt.Site
