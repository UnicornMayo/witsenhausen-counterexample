import AStatHyp
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace AppendixA.Stationary
open Real Set
set_option maxHeartbeats 1500000

lemma q_slope {S z : ℝ} (hS : 1 ≤ S) (hz : 0 ≤ z) :
    z * Q S (-z) ≤ S * Q S z := by
  rcases le_total z S with h|h
  · exact (mul_le_mul_of_nonneg_right h (Q_pos hS _).le).trans
      (mul_le_mul_of_nonneg_left (Q_neg_le hz S) (by linarith))
  have hs : 0 ≤ S := by linarith
  have hm : Q S (-z) ≤ S * exp z := by
    rw [Q, neg_neg]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le)
  have hp : z * exp z ≤ Q S z := by
    rw [Q]
    have hh := mul_le_mul_of_nonneg_right hS (exp_pos z).le
    linarith only [hh,mul_nonneg hs (exp_pos (-z)).le]
  linarith only [mul_le_mul_of_nonneg_left hm hz,mul_le_mul_of_nonneg_left hp hs]

def F (R S z : ℝ) := √(R+z) / Q S z

theorem pair_weight {R S z : ℝ} (hS : 1 ≤ S) (hR : S/2 ≤ R) (hz : 0 ≤ z) :
    F R S z + F R S (-z) ≤ √R * (1 / Q S z + 1 / Q S (-z)) := by
  have hr : 0 < R := by linarith
  have hs : 0 < S := by linarith
  have rp := sqrt_pos.mpr hr
  have en := Q_pos hS (-z)
  have ep := Q_pos hS z
  unfold F
  rw [← sub_eq_add_neg]
  rcases le_total z R with h|h
  · have hp : 2*√R * √(R+z) ≤ 2*R+z := by
      linarith only [sq_nonneg (√R-√(R+z)),sq_sqrt hr.le,sq_sqrt (show 0 ≤ R+z by linarith)]
    have hn : 2*√R * √(R-z) ≤ 2*R-z := by
      linarith only [sq_nonneg (√R-√(R-z)),sq_sqrt hr.le,sq_sqrt (sub_nonneg.mpr h)]
    field_simp
    apply le_of_mul_le_mul_left _ rp
    linarith only [mul_le_mul_of_nonneg_right hp en.le,
      mul_le_mul_of_nonneg_right hn ep.le,mul_le_mul_of_nonneg_left (Q_neg_le hz S) hz,
      congrArg (fun x => x*Q S z) (sq_sqrt hr.le),
      congrArg (fun x => x*Q S (-z)) (sq_sqrt hr.le)]
  · have hp : S * √(R+z) ≤ √R * (S+z) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,sq_sqrt (show 0 ≤ R+z by linarith),sq_sqrt hr.le]
      linarith only [mul_nonneg (show 0 ≤ 2*R-S by linarith) (mul_nonneg hs.le hz),
        mul_nonneg hr.le (sq_nonneg z)]
    have hq : √(R-z) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [hq,zero_div,add_zero]
    field_simp
    apply le_of_mul_le_mul_left _ hs
    linarith only [mul_le_mul_of_nonneg_right hp en.le,
      mul_le_mul_of_nonneg_left (q_slope hS hz) rp.le]

theorem pair_bound {R S : ℝ} (hS : 1 ≤ S) (hR : S/2 ≤ R) (z : ℝ) :
    F R S z + F R S (-z) ≤ 2*√R * (1/E (2*S-1) z) := by
  have hp {u : ℝ} (hu : 0 ≤ u) :
      F R S u + F R S (-u) ≤ 2*√R * (1/E (2*S-1) u) := by
    apply (pair_weight hS hR hu).trans
    have hh := mul_le_mul_of_nonneg_left (harmonic hS hu) (sqrt_nonneg R)
    convert hh using 1
    ring
  rcases le_total 0 z with h|h
  · exact hp h
  · have ht := hp (neg_nonneg.mpr h)
    rw [neg_neg, add_comm, E, cosh_neg] at ht
    exact ht

#print axioms pair_bound
end AppendixA.Stationary
