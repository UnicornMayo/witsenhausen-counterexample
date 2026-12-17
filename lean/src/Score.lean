import Branch
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Appendix D.5. Testing an increasing score against an interval.
For Gaussian measure a is the interval indicator divided by the density.
The testing function w agrees with a up to v and stays constant beyond v.
The cutoff m is v plus the Gaussian Mills ratio. Equal mass and one
change of sign suffice in any measure. -/

open MeasureTheory
namespace Score
noncomputable section

variable {μ : Measure ℝ} {a w f : ℝ → ℝ}

theorem push {m : ℝ} (mono : Monotone f)
    (ia : Integrable a μ) (iw : Integrable w μ)
    (iaf : Integrable (fun x => a x * f x) μ)
    (iwf : Integrable (fun x => w x * f x) μ)
    (mass : ∫ x, a x ∂μ = ∫ x, w x ∂μ)
    (left : ∀ x, x ≤ m → w x ≤ a x) (right : ∀ x, m < x → a x ≤ w x) :
    (∫ x, a x * f x ∂μ) ≤ ∫ x, w x * f x ∂μ := by
  have comp : (∫ x, a x*f x - a x*f m ∂μ) ≤ ∫ x, w x*f x - w x*f m ∂μ := by
    refine integral_mono (iaf.sub (ia.mul_const _)) (iwf.sub (iw.mul_const _)) ?_
    intro x
    dsimp only
    rw [← mul_sub, ← mul_sub]
    rcases le_or_gt x m with h | h
    · exact mul_le_mul_of_nonpos_right (left x h) (sub_nonpos.mpr (mono h))
    · exact mul_le_mul_of_nonneg_right (right x h) (sub_nonneg.mpr (mono h.le))
  rw [integral_sub iaf (ia.mul_const _),integral_sub iwf (iw.mul_const _),
    integral_mul_const,integral_mul_const,mass] at comp
  linarith only [comp]

/-- Cauchy--Schwarz with the exact squared norm, proved by projection. -/
theorem projection
    (iff' : Integrable (fun x => (f x)^2) μ)
    (iww : Integrable (fun x => (w x)^2) μ)
    (iwf : Integrable (fun x => w x*f x) μ)
    (pos : 0 < ∫ x, (w x)^2 ∂μ) :
    (∫ x, w x*f x ∂μ)^2 ≤ (∫ x, (w x)^2 ∂μ) * ∫ x, (f x)^2 ∂μ := by
  let W := ∫ x, (w x)^2 ∂μ
  let T := ∫ x, w x*f x ∂μ
  have e : 0 ≤ ∫ x, W^2*(f x)^2-2*W*T*(w x*f x)+T^2*(w x)^2 ∂μ := by
    refine integral_nonneg ?_
    intro x
    change 0 ≤ W^2*(f x)^2-2*W*T*(w x*f x)+T^2*(w x)^2
    linarith only [sq_nonneg (W*f x-T*w x)]
  have hs : Integrable (fun x => W^2*(f x)^2-2*W*T*(w x*f x)) μ :=
    (iff'.const_mul _).sub (iwf.const_mul _)
  rw [integral_add hs (iww.const_mul _),
      integral_sub (iff'.const_mul _) (iwf.const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul] at e
  apply le_of_mul_le_mul_left _ pos
  unfold W T at e
  linarith only [e]

theorem interval {m K R : ℝ} (mono : Monotone f)
    (ia : Integrable a μ) (iw : Integrable w μ)
    (iaf : Integrable (fun x => a x * f x) μ)
    (iwf : Integrable (fun x => w x * f x) μ)
    (iff' : Integrable (fun x => (f x)^2) μ)
    (iww : Integrable (fun x => (w x)^2) μ)
    (mass : ∫ x, a x ∂μ = ∫ x, w x ∂μ)
    (left : ∀ x, x ≤ m → w x ≤ a x) (right : ∀ x, m < x → a x ≤ w x)
    (pos : 0 < ∫ x, (w x)^2 ∂μ) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (bw : (∫ x, (w x)^2 ∂μ) ≤ K^2) (bf : (∫ x, (f x)^2 ∂μ) ≤ R^2) :
    (∫ x, a x * f x ∂μ) ≤ K * R := by
  refine (push mono ia iw iaf iwf mass left right).trans ?_
  have v := (projection iff' iww iwf pos).trans
    ((mul_le_mul_of_nonneg_left bf pos.le).trans (mul_le_mul_of_nonneg_right bw (sq_nonneg R)))
  nlinarith [mul_nonneg hK hR]

/-- If w is constant where it differs from a, w itself attains the bound.
In the Gaussian case w is increasing, so the estimate is sharp among
all increasing scores. -/
theorem tight {c : ℝ} (ia : Integrable a μ) (iw : Integrable w μ)
    (iaw : Integrable (fun x => a x*w x) μ)
    (iww : Integrable (fun x => (w x)^2) μ)
    (mass : ∫ x, a x ∂μ = ∫ x, w x ∂μ)
    (flat : ∀ x, a x = w x ∨ w x = c) :
    (∫ x, a x*w x ∂μ) = ∫ x, (w x)^2 ∂μ := by
  have e : (∫ x, a x*w x - a x*c ∂μ) = ∫ x, (w x)^2 - w x*c ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    dsimp only
    rcases flat x with h|h <;> rw [h] <;> ring
  rw [integral_sub iaw (ia.mul_const _),integral_sub iww (iw.mul_const _),
    integral_mul_const,integral_mul_const,mass] at e
  linarith

def P (z : ℝ) := 16*z^3-112*z^2+236*z-84
theorem primitive {φ : ℝ → ℝ} {z : ℝ} (hφ : HasDerivAt φ (-z*φ z) z) (p : 0 < φ z) :
    HasDerivAt (fun x => P x / φ x) ((115+(4*z^2-14*z+11)^2)/φ z) z := by
  have v := (hasDerivAt_id' z)
  have w : HasDerivAt P (48*z^2-224*z+236) z := by
    unfold P
    convert (((((v.pow 3).const_mul 16).sub ((v.pow 2).const_mul 112)).add
      (v.const_mul 236)).sub_const 84) using 1 <;> first | rfl | ring
  convert w.div hφ p.ne' using 1 <;> try rfl
  unfold P
  field_simp
  ring

end
end Score

