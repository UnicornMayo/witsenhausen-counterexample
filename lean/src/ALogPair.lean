import AStatTransfer
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Pair the logarithmic integral at zero.  The two tangent bounds also
give a common integrable envelope on the real line. -/
noncomputable section
namespace AppendixA.LogIntegral
open Real MeasureTheory Set Stationary
set_option maxHeartbeats 1600000

def q (a z : ℝ) := exp (-z) + (a+z)*exp z
def I (a : ℝ) := ∫ z, 1/q a z
def weightedFn (r a z : ℝ) := √(r+z)/q a z

lemma lower_plus (z : ℝ) : 0.8 ≤ exp (-2*z)+z := by
  have h := add_one_le_exp (-2*z+log 2)
  rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)] at h
  linarith only [h,log_two_gt_d9]

lemma lower_minus (z : ℝ) : 0.8 ≤ 1-z*exp (-2*z) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*z-1)) (exp_pos (-2*z)).le
  rw [← exp_add,show 2*z-1+-2*z = -1 by ring,exp_neg] at h
  have he : (exp 1)⁻¹ ≤ 0.4 := by
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [exp_one_gt_d9]
  linarith only [h,he]

variable {a r : ℝ}

lemma q_lower (ha : 0 ≤ a) (z : ℝ) : 0.8*exp |z| ≤ q a z := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h,q]
    have he : exp (-2*z)*exp z = exp (-z) := by rw [← exp_add]; congr 1; ring
    linarith only [he,mul_le_mul_of_nonneg_right (lower_plus z) (exp_pos z).le,
      mul_nonneg ha (exp_pos z).le]
  · rw [abs_of_nonpos h,q]
    have he : exp (-2*(-z))*exp (-z) = exp z := by rw [← exp_add]; congr 1; ring
    linarith only [show z*(exp (-2*(-z))*exp (-z)) = z*exp z by rw [he],
      mul_le_mul_of_nonneg_right (lower_minus (-z)) (exp_pos (-z)).le,
      mul_nonneg ha (exp_pos z).le]

theorem q_pos (ha : 0 ≤ a) (z : ℝ) : 0 < q a z :=
  lt_of_lt_of_le (by positivity) (q_lower ha z)

theorem q_integrable (ha : 0 ≤ a) : Integrable (fun z : ℝ => 1/q a z) volume := by
  have hi : Integrable (fun z : ℝ => exp (-|z|)) volume := by
    refine (even_int (fun z => by rw [abs_neg]) ?_).1
    apply (integrableOn_exp_mul_Ioi (show (-1:ℝ)<0 by norm_num) 0).congr_fun _ measurableSet_Ioi
    intro z hz
    simp only [abs_of_pos (mem_Ioi.mp hz),neg_one_mul]
  have hc : Continuous (fun z : ℝ => 1/q a z) :=
    Continuous.div continuous_const (by unfold q; fun_prop) (fun z => (q_pos ha z).ne')
  apply (hi.div_const 0.8).mono' hc.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z => ?_
  have hp := q_pos ha z
  rw [Real.norm_of_nonneg (by positivity),exp_neg,show (exp |z|)⁻¹ / 0.8 = 1/(0.8*exp |z|) by field_simp]
  exact one_div_le_one_div_of_le (by positivity) (q_lower ha z)

lemma q_neg (ha : 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) : q a (-z) ≤ q a z := by
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -z ≤ z by linarith)) ha
  unfold q
  have h := Q_neg_le hz 1
  unfold Q at h
  linarith only [h,he]

lemma q_growth (ha : 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) : z*q a (-z) ≤ q a z := by
  have h := q_slope (le_refl (1:ℝ)) hz
  have he : z*exp (-z) ≤ exp z := by
    have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (2*z)) (exp_pos (-z)).le
    rw [← exp_add,show 2*z + -z = z by ring] at h1
    linarith only [h1,mul_nonneg hz (exp_pos (-z)).le,exp_pos (-z)]
  unfold q
  unfold Q at h
  linarith only [h,mul_le_mul_of_nonneg_left he ha]

lemma pair_nonneg (ha : 0 ≤ a) (hr : 1/2 ≤ r) {z : ℝ} (hz : 0 ≤ z) :
    weightedFn r a z + weightedFn r a (-z) ≤ √r * (1/q a z + 1/q a (-z)) := by
  have h : 0 < r := by linarith
  have rp := sqrt_pos.mpr h
  have en := q_pos ha (-z)
  have ep := q_pos ha z
  unfold weightedFn
  rw [← sub_eq_add_neg]
  rcases le_total z r with hrz|hrz
  · have hp : 2*√r * √(r+z) ≤ 2*r+z := by
      linarith only [sq_nonneg (√r-√(r+z)),sq_sqrt h.le,sq_sqrt (show 0 ≤ r+z by linarith)]
    have hn : 2*√r * √(r-z) ≤ 2*r-z := by
      linarith only [sq_nonneg (√r-√(r-z)),sq_sqrt h.le,sq_sqrt (sub_nonneg.mpr hrz)]
    field_simp
    apply le_of_mul_le_mul_left _ rp
    linarith only [mul_le_mul_of_nonneg_right hp en.le,
      mul_le_mul_of_nonneg_right hn ep.le,mul_le_mul_of_nonneg_left (q_neg ha hz) hz,
      congrArg (fun x => x*q a z) (sq_sqrt h.le),
      congrArg (fun x => x*q a (-z)) (sq_sqrt h.le)]
  · have hp : √(r+z) ≤ √r * (1+z) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (show 0 ≤ r+z by linarith),sq_sqrt h.le]
      linarith only [mul_nonneg (show 0 ≤ 2*r-1 by linarith) hz,
        mul_nonneg h.le (sq_nonneg z)]
    have hq : √(r-z) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [hq,zero_div,add_zero]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hp en.le,
      mul_le_mul_of_nonneg_left (q_growth ha hz) rp.le]

lemma pair (ha : 0 ≤ a) (hr : 1/2 ≤ r) (z : ℝ) :
    weightedFn r a z + weightedFn r a (-z) ≤ √r * (1/q a z + 1/q a (-z)) := by
  rcases le_total 0 z with h|h
  · exact pair_nonneg ha hr h
  · have ht := pair_nonneg ha hr (neg_nonneg.mpr h)
    rw [neg_neg,add_comm,add_comm (1/q a (-z))] at ht
    exact ht

theorem weighted (ha : 0 ≤ a) (hr : 1/2 ≤ r) :
    Integrable (fun z : ℝ => √(r+z)/q a z) ∧
    (∫ z, √(r+z)/q a z) ≤ √r * I a := by
  have hi := q_integrable ha
  have hb := (hi.add hi.comp_neg).const_mul (√r)
  have hF : Integrable (weightedFn r a) := by
    have hcc : Continuous (weightedFn r a) := by
      unfold weightedFn
      exact Continuous.div (by fun_prop) (by unfold q; fun_prop) (fun x => (q_pos ha x).ne')
    apply hb.mono' hcc.aestronglyMeasurable
    have hnn (z : ℝ) : 0 ≤ weightedFn r a z := div_nonneg (sqrt_nonneg _) (q_pos ha _).le
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hnn z)]
      exact (le_add_of_nonneg_right (hnn (-z))).trans (pair ha hr z)
  refine ⟨hF,?_⟩
  have hcomp := integral_mono (hF.add hF.comp_neg) hb (pair ha hr)
  simp only [Pi.add_apply] at hcomp
  rw [integral_add hF hF.comp_neg,integral_neg_eq_self,integral_const_mul,
    integral_add hi hi.comp_neg, integral_neg_eq_self (fun z => 1/q a z)] at hcomp
  change (∫ z, weightedFn r a z) ≤ _
  unfold I
  linarith only [hcomp]

#print axioms weighted
end AppendixA.LogIntegral
