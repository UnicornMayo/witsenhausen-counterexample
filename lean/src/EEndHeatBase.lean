import ARisk
import AFreeMoments
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace AppendixE.End.Heat
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 1400000

def ratio (d L y : ℝ) := exp (L-d*(y-d/2))
def w (d L y : ℝ) := phi y / (1 + ratio d L y)
def score (d L y : ℝ) := d*ratio d L y / (1+ratio d L y) - y

theorem wpos (d L y : ℝ) : 0 < w d L y :=
  div_pos (phi_pos _) (add_pos zero_lt_one (exp_pos _))

theorem dw (d L y : ℝ) : HasDerivAt (w d L) (score d L y * w d L y) y := by
  have hr : HasDerivAt (ratio d L) (-d*ratio d L y) y := by
    simpa only [mul_one,neg_mul,ratio] using!
      (((((hasDerivAt_id' y).sub_const (d/2)).const_mul d).const_sub L).exp).congr_deriv
        (show exp (L-d*(y-d/2)) * -(d*1) = -d*exp (L-d*(y-d/2)) by ring)
  have hp : 0 < ratio d L y := exp_pos _
  refine ((Free.dphi y).div (hr.const_add 1) (by positivity)).congr_deriv ?_
  unfold score w
  field_simp
  ring

theorem w_cont (d L : ℝ) : Continuous (w d L) :=
  continuous_iff_continuousAt.mpr fun x => (dw d L x).continuousAt

theorem int_poly (d L a b c k e : ℝ) :
    Integrable (fun y => Free.quartic a b c k e y * w d L y) volume := by
  have hc := w_cont d L
  apply (Free.centered a b c k e).1.mono (by unfold Free.quartic; fun_prop)
  refine .of_forall fun y => ?_
  rw [norm_mul,Real.norm_eq_abs (w d L y), abs_of_pos (wpos _ _ _)]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (phi_pos _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact div_le_self (phi_pos _).le (le_add_of_nonneg_right (exp_pos _).le)

theorem score_left {d L y : ℝ} (hd : 0 ≤ d) (hl : d*(y-d/2) ≤ L) :
    d/2-y ≤ score d L y := by
  have hh : 1 ≤ ratio d L y := one_le_exp_iff.mpr (sub_nonneg.mpr hl)
  apply sub_le_sub _ le_rfl
  rw [le_div_iff₀ (by linarith : 0 < 1+ratio d L y)]
  nlinarith

theorem score_right {d L y : ℝ} (hd : 0 ≤ d) (hl : L ≤ d*(y-d/2)) :
    score d L y ≤ d/2-y := by
  have hh : ratio d L y ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr hl)
  have hp : 0 < ratio d L y := exp_pos _
  apply sub_le_sub _ le_rfl
  rw [div_le_iff₀ (by positivity)]
  nlinarith

#print axioms dw
end AppendixE.End.Heat
