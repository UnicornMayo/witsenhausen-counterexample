import ESpaceOdds
import ESpaceIntegral

/-! The exact integrated translation lower bound. The hypotheses on
Channel refer only to the two observation laws at one cut. -/
noncomputable section
namespace AppendixE.Space
open Real Set MeasureTheory AppendixA AppendixD Bayes Force
set_option maxHeartbeats 2400000

def base (d L A : ℝ) := A*exp (-(0.011/2)-L^2/(2*d^2))*(d-0.19)^2
def F (d L : ℝ) :=
  phi (d/2) * exp (L/2) *
    ((d-0.19)^2*exp (-(0.011/2)-L^2/(2*d^2))*factor d-1.09*π)
def D (S : ℝ → ℝ) (q : ℝ) := 0.04*(∫ x, S x-x ∂right q)

variable {S g : ℝ → ℝ} {q d L c A : ℝ}

namespace Channel
variable (h : Channel S q d L c A)
include h

theorem point (hs : Response S g) (y : ℝ) :
    gap S q y * test d L (base d L A) (A*1.09) (odds S q y) ≤ sensitivity S g q y := by
  have hm := hs.fit.measurable
  have hk := (overlap_K hm h.positive y).1
  have ht := (overlap_K hm h.positive y).2
  have hp : 0 ≤ gap S q y := le_trans (by linarith [h.range.1]) (h.distance y)
  have hu := mul_le_mul_of_nonneg_right (h.high y) (K_pos (odds S q y)).le
  have hn : 0 ≤ overlap S q y := by rw [hk]; unfold root K; positivity
  have hv : 0 ≤ variance source S g y := var_nonneg _ _ _ _
  unfold sensitivity
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [mul_sub,mul_one,test]
  apply sub_le_sub _ (hk.le.trans hu)
  by_cases hw : odds S q y ∈ window
  · have hw' := abs_le.mpr hw
    rw [indicator_of_mem hw]
    obtain ⟨hi,hj⟩ := h.near hm hw'
    have hd := pow_le_pow_left₀ (by linarith [h.range.1]) (h.tight y hi hj) 2
    have hg : (d-0.19)^2 * K (odds S q y)^2 ≤ variance source S g y := by
      apply le_trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
      rw [←ht,←mul_div_assoc]
      exact point_variance hs h.positive y
    apply le_trans _ (mul_le_mul_of_nonneg_left hg hn)
    rw [hk]
    let t := odds S q y
    have hb := mul_le_mul_of_nonneg_right (h.low hm hw')
      (show 0 ≤ K t^3*(d-0.19)^2 by have := K_pos t; positivity)
    unfold base poly
    unfold t at hb
    linarith only [hb]
  rw [indicator_of_notMem hw,mul_zero]
  exact mul_nonneg hn hv

theorem integral (hs : Response S g) :
    base d L A * factor d - A*1.09*π ≤ D S q := by
  have hm := hs.fit.measurable
  let f := test d L (base d L A) (A*1.09)
  have hd := fun (y : ℝ) (_ : y ∈ (univ : Set ℝ)) =>
    (odds_diff hm h.positive y).hasDerivWithinAt (s:=univ)
  have hmono := (h.mono hm).monotoneOn (s:=univ)
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ hd hmono f
  have hi := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ hd hmono f
  rw [image_univ,(h.onto hm).range_eq] at he hi
  simp only [setIntegral_univ,integrableOn_univ,smul_eq_mul] at he hi
  obtain ⟨hj,hv⟩ := stationarity hs h.positive
  rw [D,hv]
  have hb : 0 ≤ base d L A := by have := h.scale; unfold base; positivity
  exact (test_bound d L _ _ hb).trans (he.le.trans
    (integral_mono (hi.mp (test_int _ _ _ _)) hj (h.point hs)))

theorem lower (hs : Response S g) {n : ℝ} (ha : A=n*exp (L/2)*phi (d/2)) :
    n*F d L ≤ D S q := by
  apply le_trans _ (h.integral hs)
  rw [ha,F,base]
  exact le_of_eq (by ring)
end Channel

#print axioms Channel.lower
end AppendixE.Space
