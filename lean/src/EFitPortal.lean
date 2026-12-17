import EFitDirected
import EFitStrips

/-! Directed allocation of receiver risk for use in the two list folds. -/
noncomputable section
namespace AppendixE.Fit
open Real Set MeasureTheory AppendixA AppendixD
set_option maxHeartbeats 2500000
set_option maxRecDepth 5800

def portal (s t : Slot) (z p q : ℝ) (M : Law) (g : ℝ → ℝ) :=
  s.net z p q + mass p q*(M.budget s.active t.active (shift g z)-s.gross M)

theorem absent_lower (s : Slot) (z p q : ℝ) (M : Law) (g : ℝ → ℝ) (hp : p < q) :
    Slot.absent.net z p q ≤ portal Slot.absent s z p q M g :=
  le_add_of_nonneg_right (mul_nonneg (mass_pos hp).le (sub_nonneg.mpr M.absent))

theorem law_eq {M N : Law} (h : M.μ=N.μ) : M=N := by
  cases M
  cases N
  congr

theorem law_test {M N : Law} (h : ∀ f : ℝ → ℝ, Measurable f →
    (∫ x, f x ∂M.μ) = ∫ x, f x ∂N.μ) : M=N := by
  apply law_eq
  ext s hs
  have hh := h (s.indicator (fun _ => 1)) (measurable_const.indicator hs)
  simp only [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at hh
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp hh

variable {S g : ℝ → ℝ} {y p q z : ℝ}
theorem int_displacement (hs : Response S g) (hr : Retained S g y p q z)
    (o : ℝ) (ho : |o|=1) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂(displacement hs hr o ho).μ) =
    ∫ x, f (o*(S x-z)) ∂Bayes.group p q :=
  integral_map (measurable_const.mul (hs.fit.measurable.sub_const z)).aemeasurable
    hf.aestronglyMeasurable

theorem mirror_displacement (hs : Response S g) (hr : Retained S g y p q z)
    (hr' : Retained (reflect S) (reflect g) (-y) (-q) (-p) (-z)) :
    displacement hs hr (-1) (by norm_num) =
      displacement hs.mirror hr' 1 (by norm_num) := by
  apply law_test
  intro f hf
  rw [int_displacement _ _ _ _ hf,int_displacement _ _ _ _ hf,mirror_group_integral]
  simp only [reflect,neg_neg]
  exact integral_congr_ae (.of_forall fun x => by apply congrArg f;ring)

theorem mirror_debit (s : Slot) (z p q : ℝ) : s.debit (-z) (-q) (-p)=s.debit z p q := by
  unfold Slot.debit
  rw [Band.mass_refl]
  change _ * (∫ x, End.Ref.v (-z) x^4 ∂Bayes.group (-q) (-p)) =
    _ * (∫ x, End.Ref.v z x^4 ∂Bayes.group p q)
  rw [mirror_group_integral]
  simp_rw [End.Ref.neg_v,show ∀ x : ℝ, (-x)^4=x^4 by intro x; ring]

#print axioms absent_lower
#print axioms mirror_displacement
#print axioms mirror_debit
end AppendixE.Fit
