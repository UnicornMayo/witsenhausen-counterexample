import MStrictBase
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A compactly supported, continuous, zero-mean function on an interval
is the derivative of a test function in every larger open interval. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set MainPaper.Carry

variable {α a b β : ℝ}

theorem primitive (ha : α < a) (hab : a < b) (hb : b < β)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : ∀ x ∉ Ioo a b, f x = 0)
    (hi : (∫ x, f x) = 0) : ∃ F, Test (Ioo α β) F ∧ deriv F = f := by
  let F := fun y => ∫ x in a..y, f x
  have hd (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hd' : deriv F = f := funext fun x => (hd x).deriv
  refine ⟨F, ⟨contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,hd'.symm ▸ hf⟩,?_⟩,hd'⟩
  have hsub : Function.support F ⊆ Icc a b := by
    intro y hy
    change F y ≠ 0 at hy
    constructor
    · by_contra! hya
      apply hy
      rw [show F y = ∫ x in a..y, f x from rfl, intervalIntegral.integral_of_ge hya.le,
        neg_eq_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hs x (fun h => h.1.not_ge hx.2)
    · by_contra! hyb
      apply hy
      rw [show F y = ∫ x in a..y, f x from rfl, intervalIntegral.integral_of_le (hab.trans hyb).le]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hi
      exact fun x hx => hs x fun h => hx ⟨h.1,(h.2.trans hyb).le⟩
  exact (closure_minimal hsub isClosed_Icc).trans (fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩)

#print axioms primitive
end MainPaper.Strict
