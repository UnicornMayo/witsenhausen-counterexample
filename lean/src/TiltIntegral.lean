import TiltFinite
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace Tilt
open MeasureTheory Real Finset
noncomputable section

/-- The common Gaussian normalization is omitted on both sides. -/
def credit (a c : Bool) (d x w : ℝ) (r : ℝ → ℝ) :=
  ∫ y : ℝ, binary a c d x w (r y) y

theorem continuous_density (a : Bool) (d : ℝ) {Y r : ℝ → ℝ}
    (hY : Continuous Y) (hr : Continuous r) :
    Continuous (fun y => density a d (Y y) (r y)) := by
  have he : Continuous (ell a) := continuous_iff_continuousAt.mpr fun u =>
    (dell a u).continuousAt
  unfold density g
  exact continuous_exp.comp ((continuous_const.add
    (he.comp (continuous_const.add hY))).sub hr)

theorem continuous_binary (a c : Bool) (d : ℝ) {x w : ℝ} (hx : 0 < x) (hw : 0 < w)
    {r : ℝ → ℝ} (hr : Continuous r) :
    Continuous (fun y => binary a c d x w (r y) y) := by
  have hu := continuous_const.mul (f := fun _ : ℝ => x) (continuous_density a d continuous_id' hr)
  have hv := continuous_const.mul (f := fun _ : ℝ => w) (continuous_density c d continuous_id'.neg hr)
  unfold binary harmonic
  exact (hu.mul hv).div (hu.add hv) fun y =>
    (add_pos (mul_pos hx (exp_pos _)) (mul_pos hw (exp_pos _))).ne'

theorem integrable_binary (a c : Bool) {d x w : ℝ} (hd : 0 < d) (hx : 0 < x) (hw : 0 < w)
    {r : ℝ → ℝ} (hr : Continuous r) (hn : ∀ y, 0 ≤ r y) :
    Integrable (fun y => binary a c d x w (r y) y) := by
  have hi := ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).comp_add_left
    (d/2)).const_mul (x*d^2)
  refine hi.mono' (continuous_binary a c d hx hw hr).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have hu : 0 < x * density a d y (r y) := mul_pos hx (exp_pos _)
  have hv : 0 < w * density c d (-y) (r y) := mul_pos hw (exp_pos _)
  have hp : 0 ≤ binary a c d x w (r y) y :=
    (div_pos (mul_pos hu hv) (add_pos hu hv)).le
  rw [Real.norm_of_nonneg hp]
  calc
    _ ≤ x * density a d y (r y) := by simpa [binary] using harmonic_le hu hv 0
    _ ≤ x * exp (g a y d) := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (sub_le_self _ (hn y))) hx.le
    _ ≤ _ := by
      rw [exp_g a y hd, mul_assoc x, show -(1/2:ℝ)*(d/2+y)^2 = -((d/2+y)^2)/2 by ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_self (by positivity) (by linarith [extra_nonneg a (d/2+y)])) hx.le

theorem damp_nonneg {D : ℝ} (h : 1/20 < D) (y : ℝ) : 0 ≤ damp (star D) y := by
  have h1 : 1 ≤ star D := by
    unfold star slopeBase
    exact le_max_of_le_left (le_max_of_le_left
      (le_add_of_nonneg_right (div_nonneg (by norm_num) (sub_nonneg.mpr h.le))))
  have hh : 0 ≤ 11 * (1+star D)^2 - 10 := by nlinarith
  unfold damp
  positivity

theorem continuous_damp (D : ℝ) : Continuous (damp (star D)) := by
  unfold damp
  fun_prop

variable {ι κ : Type*} {R : Draw ι} {Q : Law κ}

theorem integral_avg {f : κ → ι → ℝ → ℝ}
    (hf : ∀ j ∈ Q.s, ∀ i ∈ R.s, Integrable (f j i)) :
    Integrable (fun y => avg R Q fun j i => f j i y) ∧
    (∫ y : ℝ, avg R Q fun j i => f j i y) = avg R Q (fun j i => ∫ y, f j i y) := by
  have h₁ (j : κ) (hj : j ∈ Q.s) (i : ι) (hi : i ∈ R.s) :
      Integrable (fun y => R.p i * f j i y) := (hf j hj i hi).const_mul _
  have h₂ (j : κ) (hj : j ∈ Q.s) :
      Integrable (fun y => Q.p j * ∑ i ∈ R.s, R.p i * f j i y) :=
    (integrable_finsetSum R.s (h₁ j hj)).const_mul _
  refine ⟨integrable_finsetSum Q.s h₂, ?_⟩
  unfold avg
  rw [integral_finsetSum Q.s h₂]
  refine sum_congr rfl fun j hj => ?_
  rw [integral_const_mul, integral_finsetSum R.s (h₁ j hj)]
  simp only [integral_const_mul]

/-- Appendix C binary transfer, including both actual masks and integration
over the real line. All masses are arbitrary positive endpoint weights
satisfying the per-mark adjacent ratio test. -/
theorem credit_transfer (W V : Endpoint R Q) {d : ℝ} (hd : 1/10 < d) (a c : Bool) :
    avg R Q (fun j i => credit a c (d+R.z i) (W.w j i) (V.w j i)
      (damp (star (d+R.z i)))) ≤ credit a c d (avg R Q W.w) (avg R Q V.w) (fun _ => 0) := by
  have hD (i : ι) (hi : i ∈ R.s) : 1/20 < d+R.z i := by
    linarith only [hd, (abs_le.mp (R.abs_le hi)).1]
  have h := integral_avg (R := R) (Q := Q)
    (f := fun j i y => binary a c (d+R.z i) (W.w j i) (V.w j i)
      (damp (star (d+R.z i)) y) y)
    (fun j hj i hi => integrable_binary a c (by linarith only [hD i hi]) (W.positive hj hi)
      (V.positive hj hi) (continuous_damp _) (damp_nonneg (hD i hi)))
  unfold credit
  rw [← h.2]
  exact integral_mono h.1 (integrable_binary a c (by linarith : 0 < d) W.avg_pos V.avg_pos
    continuous_const (fun _ => le_rfl)) (binary_transfer W V hd a c)

end
end Tilt

