import BBinary

/-! Attainment of the weighted Gaussian binary minimum for every positive measurable weight. -/
noncomputable section
namespace AppendixB
open MeasureTheory Real AppendixA Set
set_option maxHeartbeats 1400000

variable {w : ℝ → ℝ}

/-- At observation u, the minimizing estimate is the weighted mean of the two actions. -/
def binaryFit (w : ℝ → ℝ) (z s u : ℝ) : ℝ :=
  (w (u-z)*phi (u-z)*z + phi (u-s)*s) / (w (u-z)*phi (u-z) + phi (u-s))

theorem binaryFit_estimator (hw : ∀ y, 0 < w y) (hm : Measurable w) (z s : ℝ) :
    Estimator (binaryFit w z s) := by
  refine ⟨by unfold binaryFit phi; fun_prop,max |z| |s|,
    (abs_nonneg _).trans (le_max_left _ _),fun u => ?_⟩
  have ha := mul_pos (hw (u-z)) (phi_pos (u-z))
  have hb := phi_pos (u-s)
  refine le_trans ?_ (le_mul_of_one_le_right
    ((abs_nonneg _).trans (le_max_left _ _)) (le_add_of_nonneg_right (abs_nonneg u)))
  rw [binaryFit,abs_div,abs_of_pos (add_pos ha hb), div_le_iff₀ (add_pos ha hb)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos ha,abs_mul,abs_of_pos hb]
  linarith only [mul_le_mul_of_nonneg_left (le_max_left |z| |s|) ha.le,
    mul_le_mul_of_nonneg_left (le_max_right |z| |s|) hb.le]

theorem binaryFit_identity (hw : ∀ y, 0 < w y) (z s y : ℝ) :
    w y * riskAt (binaryFit w z s) z y + riskAt (binaryFit w z s) s (y-(s-z)) =
      (s-z)^2 / ((w y * phi y)⁻¹ + (phi (y-(s-z)))⁻¹) := by
  have ha := mul_pos (hw y) (phi_pos y)
  have hb := phi_pos (y-(s-z))
  have h := binary_identity ha hb z s (binaryFit w z s (z+y))
  have hfit : binaryFit w z s (z+y) =
      (w y * phi y*z+phi (y-(s-z))*s) / (w y*phi y+phi (y-(s-z))) := by
    rw [binaryFit,show z+y-z=y by ring,show z+y-s=y-(s-z) by ring]
  rw [sub_eq_zero.mpr hfit,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
  unfold riskAt err
  rw [show s+(y-(s-z)) = z+y by ring]
  linarith only [h]

theorem binaryFit_integrable (hw : ∀ y, 0 < w y) (hm : Measurable w) (z s : ℝ) :
    Integrable (fun y => w y * riskAt (binaryFit w z s) z y) volume := by
  have hi := pair_int hw hm (s-z)
  have hj := ((binaryFit_estimator hw hm z s).int_risk s).comp_sub_right (s-z)
  have heq : (fun y => w y * riskAt (binaryFit w z s) z y) =
      fun y => (s-z)^2 / ((w y * phi y)⁻¹ + (phi (y-(s-z)))⁻¹) -
        riskAt (binaryFit w z s) s (y-(s-z)) := by
    funext y
    exact eq_sub_of_add_eq (binaryFit_identity hw z s y)
  rw [heq]
  exact hi.sub hj

theorem pair_attained (hw : ∀ y, 0 < w y) (hm : Measurable w) (z s : ℝ) :
    pair w (s-z) = (∫ y, w y * riskAt (binaryFit w z s) z y) + risk (binaryFit w z s) s := by
  have hi := binaryFit_integrable hw hm z s
  have hj := ((binaryFit_estimator hw hm z s).int_risk s).comp_sub_right (s-z)
  rw [risk,← integral_sub_right_eq_self (riskAt (binaryFit w z s) s) (s-z),
    ← integral_add hi hj]
  simp only [pair,binaryFit_identity hw]

theorem pair_minimum (hw : ∀ y, 0 < w y) (hm : Measurable w) (z s : ℝ) :
    IsLeast {c : ℝ | ∃ g, Estimator g ∧ Integrable (fun y => w y * riskAt g z y) volume ∧
      c = (∫ y, w y * riskAt g z y) + risk g s} (pair w (s-z)) := by
  refine ⟨⟨_,binaryFit_estimator hw hm z s,binaryFit_integrable hw hm z s,
    pair_attained hw hm z s⟩,?_⟩
  rintro _ ⟨g,hg,hi,rfl⟩
  exact pair_le_weighted hg hw hm hi s

#print axioms pair_minimum
end AppendixB
