import TiltCharge

/-! Identification with the pair integrals in the continuous list inequality. -/
namespace Tilt
open MeasureTheory Real
noncomputable section

def U (a : Bool) (x z t : ℝ) :=
  x * rho a (t-z) * (exp (-((t-z)^2)/2) / √(2*π))

theorem U_even (a : Bool) (x z t : ℝ) (h : t = -z) : U a x 0 t = U a x 0 z := by
  subst t
  simp [U, rho, extra]

theorem at_midpoint (a : Bool) (x z y : ℝ) {d : ℝ} (hd : 0 < d) :
    x * density a d y 0 = d^2 * √(2*π) * U a x z (z+d/2+y) := by
  unfold density U rho
  rw [sub_zero, exp_g a y hd, show z+d/2+y-z = d/2+y by ring]
  have h : √(2*π) ≠ 0 := by positivity
  field_simp

theorem right_midpoint (a : Bool) (x z y : ℝ) {d : ℝ} (hd : 0 < d) :
    x * density a d (-y) 0 = d^2 * √(2*π) * U a x (z+d) (z+d/2+y) := by
  rw [at_midpoint a x z _ hd]
  unfold U rho extra
  rw [show z+d/2+y-(z+d) = -(z+d/2+ -y-z) by ring, neg_sq]

theorem harmonic_scale (u v r : ℝ) :
    harmonic (r*u) (r*v) = r * harmonic u v := by
  by_cases hr : r = 0
  · simp [hr, harmonic]
  unfold harmonic
  rw [← mul_add]
  field_simp

theorem pair_credit (a c : Bool) (x w z Z : ℝ) (hd : z < Z) :
    credit a c (Z-z) x w (fun _ => 0) / √(2*π) =
      (Z-z)^2 * ∫ t : ℝ, harmonic (U a x z t) (U c w Z t) := by
  have h := sub_pos.mpr hd
  unfold credit
  rw [← integral_div, ← integral_add_left_eq_self
    (fun t => harmonic (U a x z t) (U c w Z t)) (z+(Z-z)/2), ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [binary]
  rw [at_midpoint a x z y h, right_midpoint c w z y h, harmonic_scale,
    show z + (Z-z) = Z by ring]
  have hn : √(2*π) ≠ 0 := by positivity
  field_simp

end
end Tilt

namespace AppendixC.Source.Book
open Grid
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] (B : Book I)

theorem trueW_nonneg {t : Rows} (hw : adjacentCheck t = true) (i : I) :
    0 ≤ B.trueW t i := by
  unfold trueW GridSite.expected Law.avg
  apply Finset.sum_nonneg
  intro o _
  exact mul_nonneg (B.law.nonneg o)
    (((B.A i).lookup_ratio hw (B.labels i) B.nonneg o.2 o.1 o.1).1.le)

def signal (t : Rows) (i : I) :=
  Tilt.U (B.A i).mask (B.trueW t i) (B.A i).site

theorem trueCredit_eq (t : Rows) :
    B.trueCredit t =
      (∑ e ∈ B.edges, ((B.A e.2).site - (B.A e.1).site)^2 *
        ∫ y : ℝ, Tilt.harmonic (B.signal t e.1 y) (B.signal t e.2 y)) -
      ∑ i, B.trueW t i * B.trueMark i := by
  unfold trueCredit term signal
  refine congrArg (· - _) (Finset.sum_congr rfl fun e he => ?_)
  exact Tilt.pair_credit _ _ _ _ _ _ (by linarith only [B.sep e he])

end
end AppendixC.Source.Book

