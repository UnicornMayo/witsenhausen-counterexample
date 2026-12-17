import MBridgeBinaryBPrekopaQuantile
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! One-dimensional Prékopa–Leindler by interpolating normalized quantiles. -/
noncomputable section
namespace AppendixB
open MeasureTheory Real Set Prekopa
set_option maxHeartbeats 1800000

theorem prekopa {f g h : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (if_ : Integrable f volume) (ig : Integrable g volume) (ih : Integrable h volume)
    (pf : ∀ x, 0 < f x) (pg : ∀ y, 0 < g y) (ph : ∀ z, 0 < h z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hp : ∀ x y, a*log (f x)+b*log (g y) ≤ log (h (a*x+b*y))) :
    a*log (∫ x, f x)+b*log (∫ y, g y) ≤ log (∫ z, h z) := by
  let X := fun u => a*quant f u+b*quant g u
  let V := fun u => a*speed f u+b*speed g u
  let C := a*log (∫ x,f x) + b*log (∫ y,g y)
  have sx : StrictMonoOn X (Ioo 0 1) := by
    intro x hx y hy hxy
    have f' := strict_quant hf if_ pf hx hy hxy
    have g' := strict_quant hg ig pg hx hy hxy
    unfold X
    rcases ha.eq_or_lt with haa|haa
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left f'.le ha)
        (mul_lt_mul_of_pos_left g' (by linarith))
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left f' haa)
        (mul_le_mul_of_nonneg_left g'.le hb)
  have dx : ∀ u ∈ Ioo 0 1, HasDerivWithinAt X (V u) (Ioo 0 1) u := fun u hu =>
    (((deriv_quant hf if_ pf hu).const_mul a).add
      ((deriv_quant hg ig pg hu).const_mul b)).hasDerivWithinAt
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo dx sx.injOn h).mp ih.integrableOn
  have mf := mass_pos hf if_ pf
  have mg := mass_pos hg ig pg
  have hint : exp C ≤ (∫ z, h z) := by
    apply le_trans _ (setIntegral_le_integral (s:=X '' Ioo 0 1) ih
      (.of_forall (fun z => (ph z).le)))
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo dx sx.injOn h]
    have hc : (∫ _ in Ioo (0:ℝ) 1, exp C) = exp C := by
      simp [Measure.real,Real.volume_Ioo]
    refine hc.ge.trans (setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo]))
      hi measurableSet_Ioo ?_)
    intro u _
    have hsf : 0 < speed f u := div_pos mf (pf _)
    have hsg : 0 < speed g u := div_pos mg (pg _)
    have hv : 0 < V u := by
      unfold V
      rcases ha.eq_or_lt with haa|haa
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hsf.le) (mul_pos (by linarith) hsg)
      · exact add_pos_of_pos_of_nonneg (mul_pos haa hsf) (mul_nonneg hb hsg.le)
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2
      (show speed f u ∈ Ioi (0:ℝ) from hsf) (show speed g u ∈ Ioi (0:ℝ) from hsg) ha hb hab
    simp only [smul_eq_mul] at hlog
    change a*log (speed f u)+b*log (speed g u) ≤ log (V u) at hlog
    have e1 : log (speed f u) = log (∫ x,f x)-log (f (quant f u)) := log_div mf.ne' (pf _).ne'
    have e2 : log (speed g u) = log (∫ x,g x)-log (g (quant g u)) := log_div mg.ne' (pg _).ne'
    rw [e1,e2] at hlog
    have hval : a*log (f (quant f u))+b*log (g (quant g u)) ≤ log (h (X u)) := hp _ _
    rw [smul_eq_mul, abs_of_pos hv, ← log_le_log_iff (exp_pos _) (mul_pos hv (ph _)),
      log_exp,log_mul hv.ne' (ph _).ne']
    unfold C
    linarith only [hlog,hval]
  exact (le_log_iff_exp_le (mass_pos hh ih ph)).mpr hint

#print axioms prekopa
end AppendixB
