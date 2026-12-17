import MBridgeBinaryBBinaryComparison
import MBridgeBinaryBPairSupport

/-! The two masked actions. The minimum is attained by a bounded estimator
and the pointwise inequality also covers measurable estimators of infinite risk. -/
noncomputable section
namespace MainPaper.TwoActions
open MeasureTheory Real Set AppendixA AppendixB AppendixB.Binary
open scoped ENNReal
set_option maxHeartbeats 1700000

variable (p : Params) (d L : ℝ)

def loss (g : ℝ → ℝ) (y : ℝ) :=
  leftDensity p d L y * (g y-(-d/2))^2 + rightDensity p d y * (g y-d/2)^2

def fitted (y : ℝ) :=
  (leftDensity p d L y * (-d/2) + rightDensity p d y * (d/2)) /
    (leftDensity p d L y + rightDensity p d y)

lemma left_pos (y : ℝ) : 0 < leftDensity p d L y := by
  have := p.hc₁
  unfold leftDensity ell phi
  positivity

lemma right_pos (y : ℝ) : 0 < rightDensity p d y := by
  have := p.hc₂
  unfold rightDensity ell phi
  positivity

lemma overlap_pos (y : ℝ) : 0 < overlap p d L y := by
  have h1 := left_pos p d L y
  have h2 := right_pos p d y
  unfold overlap
  positivity

lemma loss_pos (g : ℝ → ℝ) (y : ℝ) : 0 ≤ loss p d L g y :=
  add_nonneg (mul_nonneg (left_pos p d L y).le (sq_nonneg _))
    (mul_nonneg (right_pos p d y).le (sq_nonneg _))

lemma overlap_int : Integrable (overlap p d L) volume := by
  refine (Tail.int_phi.comp_sub_right (d/2)).mono' ?_ ?_
  · exact (show Measurable (overlap p d L) by
      unfold overlap rightDensity leftDensity ell phi; fun_prop).aestronglyMeasurable
  refine .of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_of_pos (overlap_pos _ _ _ _)]
  have h1 := left_pos p d L y
  have h2 := right_pos p d y
  apply le_trans (b:=rightDensity p d y)
  · rw [overlap,div_le_iff₀ (add_pos h1 h2)]
    nlinarith [sq_nonneg (rightDensity p d y)]
  unfold rightDensity ell
  exact div_le_self (phi_pos _).le
    (le_add_of_nonneg_right (mul_nonneg p.hc₂ (exp_pos _).le))

lemma loss_int {g : ℝ → ℝ} (hg : Estimator g) : Integrable (loss p d L g) volume := by
  have hgm := hg.measurable
  have h1 := ((hg.int_risk (-d/2)).comp_add_right (d/2)).const_mul (exp L)
  have h2 := (hg.int_risk (d/2)).comp_sub_right (d/2)
  refine (h1.add h2).mono' ?_ ?_
  · unfold loss leftDensity rightDensity ell phi
    fun_prop
  refine .of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (loss_pos _ _ _ _ _)]
  simp only [Pi.add_apply,riskAt,err,show -d/2 + (y+d/2) = y by ring,add_sub_cancel]
  have h3 : ell p.c₁ p.α₁ (y+d/2) ≤ phi (y+d/2) :=
    div_le_self (phi_pos _).le (le_add_of_nonneg_right (mul_nonneg p.hc₁ (exp_pos _).le))
  have h4 : ell p.c₂ p.α₂ (y-d/2) ≤ phi (y-d/2) :=
    div_le_self (phi_pos _).le (le_add_of_nonneg_right (mul_nonneg p.hc₂ (exp_pos _).le))
  unfold loss leftDensity rightDensity
  convert add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (exp_pos L).le)
    (sq_nonneg (g y-(-d/2)))) (mul_le_mul_of_nonneg_right h4 (sq_nonneg (g y-d/2))) using 1
  · rfl
  ring

lemma estimator : Estimator (fitted p d L) := by
  refine ⟨by unfold fitted leftDensity rightDensity ell phi; fun_prop,|d/2|,abs_nonneg _,fun y => ?_⟩
  have h1 := left_pos p d L y
  have h2 := right_pos p d y
  refine le_trans ?_ (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg y)))
  rw [fitted,abs_div,abs_of_pos (add_pos h1 h2), div_le_iff₀ (add_pos h1 h2)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos h1,abs_mul,abs_of_pos h2,neg_div,abs_neg]
  exact le_of_eq (by ring)

lemma gap (g : ℝ → ℝ) (y : ℝ) : loss p d L g y =
    d^2*overlap p d L y +
      (leftDensity p d L y + rightDensity p d y)*(g y-fitted p d L y)^2 := by
  rw [loss, binary_identity (left_pos p d L y) (right_pos p d y), fitted,
    show d/2-(-d/2)=d by ring,overlap_eq,div_eq_mul_inv (d^2)]

lemma pointwise (g : ℝ → ℝ) (y : ℝ) : d^2*overlap p d L y ≤ loss p d L g y := by
  rw [gap]
  exact le_add_of_nonneg_right (mul_nonneg (add_pos (left_pos _ _ _ _) (right_pos _ _ _)).le
    (sq_nonneg _))

theorem minimum :
    IsLeast {c : ℝ | ∃ g, Estimator g ∧ c = ∫ y, loss p d L g y} (B p d L) := by
  rw [B,←integral_const_mul]
  refine ⟨⟨_,estimator p d L,?_⟩,?_⟩
  · exact integral_congr_ae (.of_forall fun y => by simp [gap])
  rintro _ ⟨g,hg,rfl⟩
  exact integral_mono ((overlap_int p d L).const_mul _) (loss_int p d L hg) (pointwise p d L g)

theorem minimum_extended :
    IsLeast {c : ℝ≥0∞ | ∃ g : ℝ → ℝ, Measurable g ∧
      c = ∫⁻ y, ENNReal.ofReal (loss p d L g y)} (ENNReal.ofReal (B p d L)) := by
  rw [B,←integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    ((overlap_int p d L).const_mul _) (.of_forall fun y =>
      mul_nonneg (sq_nonneg _) (overlap_pos _ _ _ _).le)]
  refine ⟨⟨_,(estimator p d L).measurable,?_⟩,?_⟩
  · exact lintegral_congr_ae (.of_forall fun y => by simp [gap])
  rintro _ ⟨g,_,rfl⟩
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (pointwise p d L g y)

theorem unmasked (h1 : p.c₁ = 0) (h2 : p.c₂ = 0) : B p d L = PairSupport.f d L := by
  simp [pair_eq h2,h1,PairSupport.f]

#print axioms minimum
#print axioms minimum_extended
#print axioms unmasked
end MainPaper.TwoActions
