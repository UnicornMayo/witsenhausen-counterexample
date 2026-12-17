import ALog
import ABase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! The scalar substitution after the Gaussian translation estimate.
The Bernstein forms avoid division at the two closed right endpoints. -/
noncomputable section
namespace AppendixA.Substitution
open Real MeasureTheory Set
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def D (t : ℝ) := 0.52-t+0.32*t^3
def ell (t : ℝ) := 5.45-16*t
def r (t : ℝ) := 2.5-log t
def K (t : ℝ) := 6.2-16*t
def s : ℝ := 5.45/16
def left (t : ℝ) := 6.1-13.5*t+(1-13.5*t)^2/20
def right (t : ℝ) := 4.26-2*t

theorem factor : 3.12*2.136^2*exp (-5)/π < 0.0306 := by
  have he : 2.7182^5 < exp 5 := by
    have he := pow_lt_pow_left₀ (show (2.7182:ℝ) < exp 1 by linarith [exp_one_gt_d9])
      (by norm_num) (show (5:ℕ) ≠ 0 by decide)
    rw [← exp_nat_mul] at he
    norm_num at he ⊢
    exact he
  rw [exp_neg]
  field_simp
  linarith only [mul_lt_mul_of_pos_left he (by norm_num : (0:ℝ)<3.14),
    mul_lt_mul_of_pos_right pi_gt_d2 (exp_pos 5)]

theorem log_scaled : (2.6:ℝ) < log 13.5 := by
  have he : exp 3 < 2.7183^3 := by
    have he := pow_lt_pow_left₀ (show exp 1 < (2.7183:ℝ) by linarith [exp_one_lt_d9])
      (exp_pos _).le (show (3:ℕ) ≠ 0 by decide)
    rw [← exp_nat_mul] at he
    norm_num at he ⊢
    exact he
  have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.4 by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [lt_log_iff_exp_lt (by norm_num),← mul_lt_mul_iff_left₀ (exp_pos 0.4),
    ← exp_add,show (2.6:ℝ)+0.4=3 by norm_num]
  linarith only [he,h]

theorem log_tangent {v : ℝ} (hv : 0 < v) (hu : v ≤ 5) :
    log v ≤ v-1-(1-v)^2/20 := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hv)
  rw [log_sqrt hv.le] at h
  have hs : √v ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have h1 : (√v+1)^2 ≤ 20 := by nlinarith [sqrt_nonneg v]
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (√v-1))
  rw [← mul_pow,show (√v-1)*(√v+1) = v-1 by nlinarith [sq_sqrt hv.le]] at h2
  linarith only [h,h2,sq_sqrt hv.le]

variable {t : ℝ}

lemma lower (ht : 0 < t) (hs : t ≤ s) : left t ≤ r t := by
  have h := log_tangent (show 0 < 13.5*t by positivity) (by unfold s at hs; linarith)
  rw [log_mul (by norm_num) ht.ne'] at h
  unfold left r
  linarith only [h,log_scaled]

lemma at_s : 2*s-1.76 < log s := by
  have h := sum_le_exp_of_nonneg (show 0 ≤ 0.76-2*s by norm_num [s]) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have he := mul_le_mul_of_nonneg_left h (exp_pos 1).le
  rw [← exp_add] at he
  rw [lt_log_iff_exp_lt (by norm_num [s]),← mul_lt_mul_iff_left₀ (exp_pos (1+(0.76-2*s))),
    ← exp_add,show 2*s-1.76+(1+(0.76-2*s)) = 0 by ring,exp_zero]
  unfold s at *
  linarith only [he,exp_one_gt_d9]

lemma at_end : (2*0.46-1.76:ℝ) < log 0.46 := by
  have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.84 by norm_num) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [lt_log_iff_exp_lt (by norm_num),← mul_lt_mul_iff_left₀ (exp_pos 0.84),
    ← exp_add,show (2*0.46-1.76+0.84:ℝ) = 0 by norm_num,exp_zero]
  linarith only [h]

lemma upper (hs : s ≤ t) (hu : t ≤ 0.46) : r t ≤ right t := by
  let u := (0.46-t)/(0.46-s)
  let v := (t-s)/(0.46-s)
  have hs' : 0 < 0.46-s := by norm_num [s]
  have hp : 0 ≤ u := div_nonneg (sub_nonneg.mpr hu) hs'.le
  have hq : 0 ≤ v := div_nonneg (sub_nonneg.mpr hs) hs'.le
  have hsum : u+v = 1 := by unfold u v; field_simp; ring
  have hmix : u*s+v*0.46 = t := by unfold u v; field_simp; ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show s ∈ Ioi (0:ℝ) by norm_num [s]) (show (0.46:ℝ) ∈ Ioi 0 by norm_num) hp hq hsum
  simp only [smul_eq_mul,hmix] at h
  unfold r right
  linarith only [h,hsum,hmix,mul_le_mul_of_nonneg_left at_s.le hp,
    mul_le_mul_of_nonneg_left at_end.le hq]

lemma poly_left (ht : 0 ≤ t) (hs : t ≤ s) :
    0.0306 * coeff t^2 * left t ≤ D t^2 * (left t-ell t) := by
  have he : s^8 * (D t^2*(left t-ell t)-0.0306*coeff t^2*left t) =
      109/100000*(s-t)^8+
      686373/32000000*t*(s-t)^7+
      13659063263/204800000000*t^2*(s-t)^6+
      2189225615793/16384000000000*t^3*(s-t)^5+
      1874833963782733/13107200000000000*t^4*(s-t)^4+
      5258464947100847501/33554432000000000000*t^5*(s-t)^3+
      6002125763004435892647/42949672960000000000000*t^6*(s-t)^2+
      525394537816483965087/8589934592000000000000*t^7*(s-t)+
      1650829540752067676913/171798691840000000000000*t^8 := by
    unfold s D ell left coeff
    ring
  have hy : 0 ≤ s-t := sub_nonneg.mpr hs
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ (show 0 < s^8 by norm_num [s])
  rw [he]
  positivity

lemma poly_right (hs : s ≤ t) (hu : t ≤ 0.46) :
    0.0306 * coeff t^2 * right t ≤ D t^2 * (right t-ell t) := by
  have he : (0.46-s)^7 * (D t^2*(right t-ell t)-0.0306*coeff t^2*right t) =
      268470885957942591/16777216000000000000*(0.46-t)^7+
      1697476679888580081/20971520000000000000*(t-s)*(0.46-t)^6+
      16246545004299202289/104857600000000000000*(t-s)^2*(0.46-t)^5+
      4492640668467312229/32768000000000000000*(t-s)^3*(0.46-t)^4+
      33580289330150869/640000000000000000*(t-s)^4*(0.46-t)^3+
      423299053024247/80000000000000000*(t-s)^5*(0.46-t)^2+
      32702810812703/62500000000000000*(t-s)^6*(0.46-t)+
      2350965125001/3906250000000000*(t-s)^7 := by
    unfold s D ell right coeff
    ring
  have hx : 0 ≤ t-s := sub_nonneg.mpr hs
  have hy : 0 ≤ 0.46-t := sub_nonneg.mpr hu
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ (show 0 < (0.46-s)^7 by norm_num [s])
  rw [he]
  positivity

theorem r_lower (ht : 0 < t) (hu : t ≤ 0.46) : 1/2 ≤ r t := by
  unfold r
  linarith only [hu,log_le_sub_one_of_pos ht]

theorem gap (ht : 0 < t) : 0.07 < r t - K t := by
  have h := log_le_sub_one_of_pos (show 0 < 2^4*t by positivity)
  rw [log_mul (by norm_num) ht.ne',log_pow] at h
  unfold r K
  push_cast at h
  linarith only [h,log_two_gt_d9]

lemma D_pos (ht : 0 < t) (hu : t ≤ 0.46) : 0 < D t := by
  unfold D
  linarith only [hu,pow_pos ht 3]

lemma compare {x : ℝ} (hr : 0 < r t) (hx : 0 < x) (he : 0 ≤ ell t*(r t-x))
    (hp : 0.0306*coeff t^2*x ≤ D t^2*(x-ell t)) :
    0.0306*coeff t^2*r t ≤ D t^2*(r t-ell t) := by
  apply le_of_mul_le_mul_left _ hx
  linarith only [mul_le_mul_of_nonneg_left hp hr.le,
    mul_nonneg (sq_nonneg (D t)) he]

theorem scalar_mul (ht : 0 < t) (hu : t ≤ 0.46) :
    0.0306*coeff t^2*r t ≤ D t^2*(r t-ell t) := by
  have hr : 0 < r t := by linarith only [r_lower ht hu]
  rcases le_total t s with hs|hs
  · have hx : 0 < left t := by
      unfold left
      unfold s at hs
      linarith only [hs,sq_nonneg (1-13.5*t)]
    have he : 0 ≤ ell t := by unfold ell; unfold s at hs; linarith
    exact compare hr hx (mul_nonneg he (sub_nonneg.mpr (lower ht hs))) (poly_left ht.le hs)
  · have hx : 0 < right t := by unfold right; linarith
    have he : ell t ≤ 0 := by unfold ell; unfold s at hs; linarith
    exact compare hr hx (mul_nonneg_of_nonpos_of_nonpos he (sub_nonpos.mpr (upper hs hu)))
      (poly_right hs hu)

theorem scalar (ht : 0 < t) (hu : t ≤ 0.46) :
    0.0306*coeff t^2 ≤ D t^2*(1-ell t/r t) := by
  have hr : 0 < r t := by linarith only [r_lower ht hu]
  rw [show 1-ell t/r t = (r t-ell t)/r t by rw [sub_div,div_self hr.ne'],← mul_div_assoc,le_div_iff₀ hr]
  exact scalar_mul ht hu

open LogIntegral in
theorem product (ht : 0 < t) (hu : t ≤ 0.46) :
    2.136*t*coeff t*exp (-5/2)/√π * (√(r t) * I (r t-K t)) ≤ t*D t := by
  have hr : 0 < r t := by linarith only [r_lower ht hu]
  have hc : 0 ≤ r t-K t := by linarith only [gap ht]
  have hm : 0 < r t-ell t := by
    have h := gap ht
    unfold K at h
    unfold ell
    linarith
  have hi : (r t-ell t)*I (r t-K t)^2 ≤ 3.12 := by
    rw [show r t-ell t = r t-K t+3/4 by unfold ell K; ring]
    exact (bound hc).le
  have hf : 2.136^2*exp (-5)/π * (coeff t^2*r t*I (r t-K t)^2) ≤ D t^2 := by
    apply le_of_mul_le_mul_left _ hm
    have h1 := mul_le_mul_of_nonneg_left hi
      (show 0 ≤ 2.136^2*exp (-5)/π * (coeff t^2*r t) by positivity)
    have h2 := mul_le_mul_of_nonneg_right factor.le (show 0 ≤ coeff t^2*r t by positivity)
    rw [mul_assoc 3.12, mul_div_assoc] at h2
    linarith only [h1,h2,scalar_mul ht hu]
  apply le_of_sq_le_sq _ (mul_pos ht (D_pos ht hu)).le
  have he : exp (-5/2)^2 = exp (-5) := by rw [pow_two,← exp_add]; congr 1; ring
  simp only [mul_pow,div_pow,sq_sqrt pi_pos.le,sq_sqrt hr.le,he]
  convert mul_le_mul_of_nonneg_left hf (sq_nonneg t) using 1
  ring

#print axioms factor
#print axioms scalar
#print axioms product
end AppendixA.Substitution
