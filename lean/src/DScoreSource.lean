import DScoreMass
import DScoreSign

/-! Gaussian source and the rational lower bound on earlier mass in D.5. -/
noncomputable section
namespace AppendixD.Switch
open Real Set MeasureTheory ProbabilityTheory NormalTail Bayes
set_option maxHeartbeats 1500000

def γ (x : ℝ) := φ (x/5)/5
def drift (y r : ℝ) := y*r/25+r^2/50
def lower (y c : ℝ) := c+2.20+(y/25-1/6)*c^2/2-y*(2.20)^2/50-(c^3+2.20^3)/150

theorem γ_pos (x : ℝ) : 0 < γ x := div_pos (phi_pos _) (by norm_num)

theorem pdf (x : ℝ) : gaussianPDFReal 0 25 x = γ x := by
  have hs : √(25:ℝ) = 5 := by
    rw [show (25:ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold γ
  rw [← phi_eq]
  unfold gaussianPDFReal AppendixA.phi
  rw [show ((25:NNReal):ℝ) = 25 by norm_num, Real.sqrt_mul (by positivity), hs, sub_zero,
    show -(x^2)/(2*25) = -((x/5)^2)/2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem source_int (f : ℝ → ℝ) : (∫ x, f x ∂source) = ∫ x, γ x*f x := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [smul_eq_mul,pdf]

theorem source_set {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ x in s, f x ∂source) = ∫ x in s, γ x*f x := by
  rw [←integral_indicator hs,source_int,← integral_indicator hs]
  congr 1
  funext x
  by_cases h : x ∈ s <;> simp [h]

theorem source_tail (t : ℝ) : source.real (Ici t) = Q (t/5) := by
  have h := Measure.integral_comp_mul_left ((Ici t).indicator γ) 5
  have he : (fun x => (Ici t).indicator γ (5*x)) =
      (fun x => (Ici (t/5)).indicator φ x / 5) := by
    funext x
    by_cases hx : t/5 ≤ x
    · rw [indicator_of_mem (show 5*x ∈ Ici t from by change t ≤ 5*x; linarith),
        indicator_of_mem (show x ∈ Ici (t/5) from hx),γ, show 5*x/5 = x by ring]
    · rw [indicator_of_notMem (show 5*x ∉ Ici t from by simp; linarith),
        indicator_of_notMem (show x ∉ Ici (t/5) from hx),zero_div]
  rw [he,integral_div,integral_indicator measurableSet_Ici,integral_indicator measurableSet_Ici,
    smul_eq_mul,abs_of_pos (by positivity)] at h
  have h1 := source_set (s:=Ici t) measurableSet_Ici (fun _ => (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one] at h1
  unfold Q
  rw [h1]
  linarith only [h]

theorem γ_shift (y h : ℝ) : γ (y+h) = γ y * exp (-drift y h) := by
  unfold γ φ drift
  rw [div_mul_eq_mul_div,mul_assoc,← exp_add]
  ring_nf

theorem tail_norm (y r : ℝ) :
    source.real (Ici (y+r)) = γ y * 5 * ratio ((y+r)/5) * exp (-drift y r) := by
  rw [source_tail]
  calc
    _ = γ (y+r)*5*ratio ((y+r)/5) := by
      unfold γ ratio
      rw [div_mul_cancel₀ _ (by norm_num),mul_div_cancel₀ _ (phi_pos _).ne']
    _ = _ := by rw [γ_shift]; ring

private theorem primitive (a b k : ℝ) :
    (∫ h in a..b, 1+k*h-h^2/50) =
      (b+k*b^2/2-b^3/150)-(a+k*a^2/2-a^3/150) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun h => h+k*h^2/2-h^3/150)
  · intro h _
    convert! ((hasDerivAt_id' h).add ((((hasDerivAt_id' h).pow 2).const_mul k).div_const 2)).sub
      (((hasDerivAt_id' h).pow 3).div_const 150) using 1
    ring
  exact (show Continuous (fun h : ℝ => 1+k*h-h^2/50) by fun_prop).intervalIntegrable _ _

def tangent (y h : ℝ) := 1 - y*h/25-h^2/50-max (-h) 0/6

theorem tangent_int (y c : ℝ) (hc : 0 ≤ c) :
    (∫ h in -c..2.20, tangent y h) = lower y c := by
  have hi (a b : ℝ) : IntervalIntegrable (tangent y) volume a b := (show Continuous (tangent y) by unfold tangent; fun_prop).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-c) 0) (hi 0 2.20)]
  have hL : (∫ h in -c..0, tangent y h) = ∫ h in -c..0, 1+(-y/25+1/6)*h-h^2/50 := by
    apply intervalIntegral.integral_congr
    intro h hh
    rw [uIcc_of_le (by linarith : -c ≤ 0)] at hh
    rw [tangent,max_eq_left (neg_nonneg.mpr hh.2)]
    ring
  have hR : (∫ h in (0:ℝ)..2.20, tangent y h) = ∫ h in (0:ℝ)..2.20, 1+(-y/25)*h-h^2/50 := by
    apply intervalIntegral.integral_congr
    intro h hh
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2.20)] at hh
    rw [tangent,max_eq_right (neg_nonpos.mpr hh.1)]
    ring
  rw [hL,hR,primitive,primitive,lower]
  ring

theorem old_lower {y y₀ r c C : ℝ} (hy : y₀ ≤ y) (hr : 2.20 ≤ r) (hc : 0 ≤ c) :
    γ y * exp (C-(y-y₀)*r/25) * lower y₀ c ≤ ∫ x, oldWeight y c C x ∂source := by
  unfold oldWeight
  rw [integral_indicator measurableSet_Ioo,source_set measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith : y-c ≤ y+2.20),
    sub_eq_add_neg y c,← intervalIntegral.integral_comp_add_left,← tangent_int _ _ hc,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
  · exact (show Continuous (fun h => γ y * exp (C-(y-y₀)*r/25) * tangent y₀ h)
       by unfold tangent; fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun h => γ (y+h)*exp (C-max (y-(y+h)) 0/6))
       by unfold γ φ; fun_prop).intervalIntegrable _ _
  intro h hh
  rw [γ_shift,show y-(y+h) = -h by ring,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (γ_pos y).le
  refine le_trans (mul_le_mul_of_nonneg_left
    (show tangent y₀ h ≤ exp (-y₀*h/25-h^2/50-max (-h) 0/6) from
      (by unfold tangent; linarith only [Real.add_one_le_exp (-y₀*h/25-h^2/50-max (-h) 0/6)]))
      (exp_pos _).le) ?_
  rw [←exp_add,←exp_add,exp_le_exp,drift]
  linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (hh.2.trans hr))]

def R (x : ℝ) := (x^2+2)/(x*(x^2+3))

theorem R_pos {x : ℝ} (hx : 0 < x) : 0 < R x := by unfold R; positivity

theorem R_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : R b ≤ R a := by
  have hb := ha.trans_le hab
  unfold R
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hd : 0 ≤ a^2*b^2+2*a^2+2*b^2-a*b+6 := by
    nlinarith only [sq_nonneg a,sq_nonneg b,sq_nonneg (a*b),sq_nonneg (a-b)]
  linarith only [mul_nonneg (sub_nonneg.mpr hab) hd]

theorem source_comparison {y y₀ r c C T : ℝ} (hy : y₀ ≤ y) (h₀ : 0 ≤ y₀)
    (hr : 2.20 ≤ r) (hc : 0 ≤ c)
    (hm : (∫ x, oldWeight y c C x ∂source) ≤ source.real (Ici (y+r)) * exp T) :
    lower y₀ c ≤ 5 * R ((y₀+r)/5) * exp (T-C-drift y₀ r) := by
  have h := (old_lower hy hr hc).trans hm
  rw [tail_norm] at h
  have hr₀ : 0 < (y₀+r)/5 := by linarith
  have hR := (ratio_bounds (by linarith : 0 < (y+r)/5)).2.le.trans
    (R_anti hr₀ (by linarith))
  refine le_of_mul_le_mul_left (h.trans ?_) (mul_pos (γ_pos y) (exp_pos _))
  calc
    _ ≤ γ y * 5 * R ((y₀+r)/5) * exp (-drift y r) * exp T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR
        (mul_nonneg (γ_pos _).le (by norm_num))) (exp_pos _).le) (exp_pos _).le
    _ = _ := by
      rw [mul_assoc (_ * 5 * _) (exp _) (exp _),← exp_add,
        show -drift y r + T = C-(y-y₀)*r/25+(T-C-drift y₀ r) by unfold drift; ring,exp_add]
      ring

#print axioms source_comparison
end AppendixD.Switch
