import MBridgeBinaryMinimum

/-! Equation (one-test), including equality for the harmonic overlap. -/
noncomputable section
namespace MainPaper.TwoActions
open MeasureTheory Real Set AppendixA AppendixB AppendixB.Binary
set_option maxHeartbeats 1400000

variable (p : Params) (d L : ℝ)

def testMass (h : ℝ → ℝ) (y : ℝ) :=
  h y ^ 2 * (1 / leftDensity p d L y + 1 / rightDensity p d y)

theorem positive_integral : 0 < ∫ y, overlap p d L y := by
  rw [integral_pos_iff_support_of_nonneg (fun y => (overlap_pos _ _ _ y).le) (overlap_int p d L)]
  have he : Function.support (overlap p d L) = univ :=
    eq_univ_of_forall fun y => (overlap_pos p d L y).ne'
  rw [he]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

lemma mass_eq (h : ℝ → ℝ) (y : ℝ) :
    testMass p d L h y = h y^2 / overlap p d L y := by
  rw [testMass,one_div,one_div,overlap_eq,div_inv_eq_mul]

lemma trial (h : ℝ → ℝ) (c y : ℝ) :
    2*c*h y - c^2*testMass p d L h y ≤ overlap p d L y := by
  rw [mass_eq,←mul_div_assoc,sub_le_comm,le_div_iff₀ (overlap_pos p d L y)]
  linarith only [sq_nonneg (c*h y - overlap p d L y)]

theorem test_integrable (h : ℝ → ℝ) (hm : AEStronglyMeasurable h volume)
    (hp : 0 < ∫ y, testMass p d L h y) : Integrable h volume := by
  have hi : Integrable (testMass p d L h) volume := by
    by_contra hn
    exact hp.ne' (integral_undef hn)
  refine ((overlap_int p d L).add hi).mono' hm (.of_forall fun y => ?_)
  have hl := trial p d L h 1 y
  have hr := trial p d L h (-1) y
  rw [Pi.add_apply,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [hl,hr],by linarith only [hl,hr]⟩

theorem one_test (h : ℝ → ℝ) (hp : 0 < ∫ y, testMass p d L h y) :
    d^2 * (∫ y, h y)^2 / (∫ y, testMass p d L h y) ≤ B p d L := by
  rw [B,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
  by_cases hi : Integrable h volume
  · have ht : Integrable (testMass p d L h) volume := by
      by_contra hn
      exact hp.ne' (integral_undef hn)
    let c := (∫ y, h y) / (∫ y, testMass p d L h y)
    have hx := integral_mono ((hi.const_mul (2*c)).sub (ht.const_mul (c^2)))
      (overlap_int p d L) (trial p d L h c)
    simp only [Pi.sub_apply,integral_sub (hi.const_mul _) (ht.const_mul _),integral_const_mul] at hx
    refine le_trans (le_of_eq ?_) hx
    unfold c
    field_simp
    ring
  rw [integral_undef hi,zero_pow (by decide : 2 ≠ 0),zero_div]
  exact (positive_integral p d L).le

theorem one_test_equal :
    0 < (∫ y, testMass p d L (overlap p d L) y) ∧
    d^2 * (∫ y, overlap p d L y)^2 / (∫ y, testMass p d L (overlap p d L) y) = B p d L := by
  have he (y : ℝ) : testMass p d L (overlap p d L) y = overlap p d L y := by
    rw [mass_eq,sq,mul_div_cancel_right₀ _ (overlap_pos p d L y).ne']
  simp_rw [he]
  have hp := positive_integral p d L
  exact ⟨hp,by rw [B,mul_div_assoc,sq (∫ y, overlap p d L y),mul_div_cancel_right₀ _ hp.ne']⟩

#print axioms test_integrable
#print axioms one_test
#print axioms one_test_equal
end MainPaper.TwoActions
