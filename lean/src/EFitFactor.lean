import EFitExpRat
import EFitTerminalTests

/-! A convex exponential secant controls the shrinkage factor in
the terminal binary estimate. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real MeasureTheory Set Stop
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

def Factor (Y K : ℝ) := ∀ t b : ℝ, t ∈ Icc 3.80 8.03 → b ≤ Y →
  K^2*End.binary t b ≤ lowerBinary t b

def num (t b : ℝ) :=
   0.0107*exp (0.0107/2)*(0.375/2+(exp (0.375*(t/2+b/t))-0.96)/0.375)

theorem convex_num {Y K : ℝ} (hy : 0 ≤ Y) (hk : 0 ≤ K)
    (h₀ : num 3.80 Y ≤ (1-K)*3.80) (h₁ : num 8.03 Y ≤ (1-K)*8.03) : Factor Y K := by
  intro t b ht hb
  have hp : 0 < t := by linarith only [ht.1]
  let a := (8.03-t)/4.23
  let c := (t-3.80)/4.23
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht.2) (by norm_num)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr ht.1) (by norm_num)
  have hs : a+c=1 := by unfold a c;ring
  have he : a*3.80+c*8.03=t := by unfold a c;ring
  have hv : 0.375*(t/2+b/t) ≤ a*(0.375*(3.80/2+Y/3.80))+c*(0.375*(8.03/2+Y/8.03)) := by
    have hl := mul_nonneg hy (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))
    unfold a c
    field_simp
    linarith only [hl,hb]
  have hj := convexOn_exp.2 (mem_univ (0.375*(3.80/2+Y/3.80)))
    (mem_univ (0.375*(8.03/2+Y/8.03))) ha hc hs
  simp only [smul_eq_mul] at hj
  have ht' : num t b ≤ (1-K)*t := by
    have hg := (exp_le_exp.mpr hv).trans hj
    have hi : num t b ≤ a*num 3.80 Y + c*num 8.03 Y := by
      unfold num
      have hh := mul_le_mul_of_nonneg_left hg (exp_pos (0.0107/2)).le
      rw [show a=1-c by linarith only [hs]] at hh ⊢
      simp only [div_eq_mul_inv,show (0.375:ℝ)⁻¹=8/3 by norm_num] at hh ⊢
      linarith only [hh]
    refine hi.trans ((add_le_add (mul_le_mul_of_nonneg_left h₀ ha)
      (mul_le_mul_of_nonneg_left h₁ hc)).trans_eq ?_)
    linarith only [congrArg (fun x => (1-K)*x) he]
  have hq : K ≤ 1-0.0107*exp (0.0107/2)/t*(0.375/2+
      (exp (0.375*(t/2+b/t))-0.96)/0.375) := by
    rw [div_mul_eq_mul_div,le_sub_comm,div_le_iff₀ hp]
    exact ht'
  rw [lowerBinary,mul_comm (End.binary _ _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk (hq.trans (le_max_left _ _)) 2)
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun v => (End.Wpos t b v).le))

def highNum (t b : ℚ) :=
   0.0107*up (0.0107/2)*(0.375/2+(up (0.375*(t/2+b/t))-0.96)/0.375)

theorem endpoint (t b K : ℚ) (h : highNum t b ≤ (1-K)*t) (hk : (K:ℝ) ≤ 1) (ht : 0 ≤ (t:ℝ)) :
    num t b ≤ (1-(K:ℝ))*t := by
  have h₁ := up_bound (0.0107/2)
  have h₂ := up_bound (0.375*(t/2+b/t))
  have h₃ := (Rat.cast_le (K:=ℝ)).mpr h
  unfold highNum at h₃
  push_cast at h₁ h₂ h₃
  unfold num
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right h₂ _) (by norm_num)))
    (by positivity : 0 ≤ 0.0107*exp (0.0107/2))) ?_
  rcases _root_.le_total 0 (0.375/2+((up (0.375*(t/2+b/t)):ℝ)-0.96)/0.375) with hh|hh
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hh).trans h₃
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh).trans (mul_nonneg (sub_nonneg.mpr hk) ht)

theorem low_factor : Factor 5 0.98 := by
  apply convex_num (by norm_num) (by norm_num)
  · convert endpoint 3.80 5 0.98 (by decide +kernel) (by norm_num) (by norm_num) using 1 <;> norm_num
  convert endpoint 8.03 5 0.98 (by decide +kernel) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem high_factor : Factor 7.14 0.975 := by
  apply convex_num (by norm_num) (by norm_num)
  · convert endpoint 3.80 7.14 0.975 (by decide +kernel) (by norm_num) (by norm_num) using 1 <;> norm_num
  convert endpoint 8.03 7.14 0.975 (by decide +kernel) (by norm_num) (by norm_num) using 1 <;> norm_num

#print axioms low_factor
#print axioms high_factor
end AppendixE.Fit.GT
