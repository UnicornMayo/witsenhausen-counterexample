import DSlopeSource
import DTiltNumbers
import DScalar

/-! Test a conditional moment by the sign of an unnormalised integral.
The crossing argument transfers the sign through monotone tilts. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {a b r c t A B L U y : ℝ}

def wt (y x : ℝ) := exp ((-y/25)*x-x^2/50)
def test (p : ℝ → ℝ) (A : ℝ) (w : ℝ → ℝ) (a b : ℝ) :=
  ∫ x in Icc a b, (p x-A)*w x

theorem test_le {p : ℝ → ℝ} (hp : Continuous p) (h : L < U)
    (hl : L = a+y) (hu : U = b+y) (he : test p A (wt y) a b ≤ 0) :
    (∫ x, p (x-y) ∂group L U) ≤ A := by
  let _ := group_prob h
  have hi : Integrable (fun x => p (x-y)) (group L U) :=
    (group_id _ _).int (f:=fun z => p (z-y)) (by fun_prop)
  have hv : (∫ x, p (x-y)-A ∂group L U) =
      (((source (Icc L U))⁻¹).toReal * gaussianPDFReal 0 25 y) * test p A (wt y) a b := by
    rw [integral_group,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h.le]
    have hab : a ≤ b := by linarith
    rw [hl,hu,← intervalIntegral.integral_comp_add_right,test,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab,mul_assoc ((source _)⁻¹).toReal (gaussianPDFReal 0 25 y) _,
      ← intervalIntegral.integral_const_mul (gaussianPDFReal 0 25 y)]
    congr 2
    ext x
    rw [pdf_translate,add_sub_cancel_right,mul_assoc,mul_comm (Trunc.w _ _ _)]
    unfold wt Trunc.w
    ring_nf
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at hv
  apply sub_nonpos.mp
  rw [hv]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg ENNReal.toReal_nonneg (gaussianPDFReal_nonneg ..)) he

theorem test_formula {p w : ℝ → ℝ} (hp : Continuous p) (hw : Continuous w) :
    test p A w a b = (∫ x in Icc a b, p x*w x) - A * (∫ x in Icc a b, w x) := by
  unfold test
  simp only [sub_mul]
  rw [integral_sub (f:=fun x => p x * w x) (g:=fun x => A * w x)
    ((hp.mul hw).integrableOn_Icc) ((continuous_const.mul hw).integrableOn_Icc),
    integral_const_mul]

theorem parts {f : ℝ → ℝ} (hf : Continuous f) (ha : a ≤ r) (hb : r ≤ b) :
    (∫ x in Icc a b, f x) = (∫ x in Icc a r, f x) + ∫ x in Icc r b, f x := by
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha,
    ← intervalIntegral.integral_of_le hb,← intervalIntegral.integral_of_le (ha.trans hb)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

/-- Restriction below the unique sign change of the integrand. -/
theorem truncate {f : ℝ → ℝ} (hf : Continuous f) (hl : a ≤ r) (hu : r ≤ b)
    (ht : ∀ x ∈ Icc a b, f x ≤ 0 ∨ x > t)
    (hp : ∀ x ∈ Icc t b, 0 ≤ f x) (he : (∫ x in Icc a b, f x) ≤ 0) :
    (∫ x in Icc a r, f x) ≤ 0 := by
  rcases le_total r t with h|h
  · exact setIntegral_nonpos measurableSet_Icc fun x hx =>
      (ht x ⟨hx.1,hx.2.trans hu⟩).resolve_right (not_lt.mpr (hx.2.trans h))
  rw [parts hf hl hu] at he
  have hv : 0 ≤ ∫ x in Icc r b, f x :=
    setIntegral_nonneg measurableSet_Icc fun x hx => hp x ⟨h.trans hx.1,hx.2⟩
  linarith only [hv,he]

theorem transfer {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hc : 0 ≤ c) (hm : ∀ x ∈ Icc a b, g x ≤ c * f x)
    (he : (∫ x in Icc a b, f x) ≤ 0) : (∫ x in Icc a b, g x) ≤ 0 := by
  have hh : (∫ x in Icc a b, g x) ≤ ∫ x in Icc a b, c*f x :=
    setIntegral_mono_on hg.integrableOn_Icc (continuous_const.mul hf).integrableOn_Icc
      measurableSet_Icc hm
  rw [integral_const_mul] at hh
  exact hh.trans (mul_nonpos_of_nonneg_of_nonpos hc he)

theorem side {R M : ℝ} (hc : -y/25 ≤ c) (ha : a ≤ 0) (hr : 0 ≤ r) (hm : 0 ≤ M)
    (hu : r ≤ R) (he : (∫ x in Icc 0 R, (x-M)*exp (c*x)) ≤ 0) :
    test (fun x => max x 0) M (wt y) a r ≤ 0 := by
  unfold test
  rw [split_int (by unfold wt; fun_prop) ha hr]
  apply add_nonpos
  · apply setIntegral_nonpos measurableSet_Icc
    intro x hx
    simp only [max_eq_right hx.2]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le
  have ht := truncate (t:=M) (by fun_prop) hr hu (fun x _ => by
    rcases le_or_gt x M with h|h
    · exact Or.inl (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (exp_pos _).le)
    exact Or.inr h) (fun x hx => mul_nonneg (sub_nonneg.mpr hx.1) (exp_pos _).le) he
  refine transfer (by fun_prop) (by unfold wt; fun_prop) (exp_pos ((-y/25-c)*M-M^2/50)).le ?_ ht
  intro x hx
  change (max x 0-M)*wt y x ≤ _
  rw [max_eq_left hx.1,mul_left_comm,← exp_add,wt]
  rcases le_total x M with h|h
  · apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr h)
    exact exp_le_exp.mpr (by linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h),pow_le_pow_left₀ hx.1 h 2])
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  exact exp_le_exp.mpr (by linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h),pow_le_pow_left₀ hm h 2])

theorem side_neg {R M : ℝ} (hc : y/25 ≤ c) (ha : a ≤ 0) (hr : 0 ≤ r) (hm : 0 ≤ M)
    (hu : -a ≤ R) (he : (∫ x in Icc 0 R, (x-M)*exp (c*x)) ≤ 0) :
    test (fun x => max (-x) 0) M (wt y) a r ≤ 0 := by
  have h := side (y:=-y) (a:=-r) (r:=-a) (by linarith : - -y/25 ≤ c)
    (by linarith) (by linarith) hm hu he
  unfold test at *
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_comp_neg] at h
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith)]
  simpa only [wt,neg_neg,neg_div,neg_mul,mul_neg,neg_sq] using h
end AppendixD.Bayes
