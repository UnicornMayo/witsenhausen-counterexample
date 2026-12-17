import ARisk
import AElement

/-! A single centered Gaussian trial suffices to separate nearby actions.
Its width is fixed. No interpolation table is required. -/
noncomputable section
namespace AppendixA
open MeasureTheory Real
set_option maxHeartbeats 1500000

namespace Equal
def trial (y : ℝ) := exp (-(3/4:ℝ)*y^2)
def bump (y : ℝ) := exp (-(1:ℝ)*y^2)
def scale (d : ℝ) := √(2*π) * exp (3*d^2/16)

lemma trial_sq (y d : ℝ) :
    trial y ^ 2 = phi (y+d/2) * (scale d * bump (y-d/4)) := by
  unfold trial phi scale bump
  rw [sq]
  have hp : 0 < √(2*π) := by positivity
  field_simp
  simp only [sq,← exp_add]
  congr 1
  ring

lemma one_side {p f a : ℝ} (hp : 0 < p) (h : f^2 = p*a) (q v : ℝ) :
    2*q*f*v ≤ v^2*p+q^2*a := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [sq_nonneg (p*v-q*f),congrArg (fun x => q^2*x) h]

theorem point (g : ℝ → ℝ) (m s q y : ℝ) :
    2*q*(s-m)*trial y ≤ riskAt g m (y+(s-m)/2)+riskAt g s (y-(s-m)/2)+
    q^2*scale (s-m)*(bump (y-(s-m)/4)+bump (y+(s-m)/4)) := by
  let d := s-m
  have he : trial y ^ 2 = phi (y-d/2) * (scale d * bump (y+d/4)) := by
    simpa only [scale,neg_sq,neg_div,← sub_eq_add_neg,sub_neg_eq_add] using trial_sq y (-d)
  have h1 := one_side (phi_pos _) (trial_sq y d) q (err g m (y+d/2))
  have h2 := one_side (phi_pos _) he (-q) (err g s (y-d/2))
  have ht : err g m (y+d/2)-err g s (y-d/2) = s-m := by
    unfold err
    rw [show m+(y+d/2) = s+(y-d/2) by unfold d; ring]
    ring
  unfold riskAt
  dsimp only [d] at h1 h2 ht
  linarith only [h1,h2,congrArg (fun x => 2*q*trial y*x) ht]

theorem integrated {g : ℝ → ℝ} (hg : Estimator g) (m s q : ℝ) :
    2*q*(s-m)*√(π/(3/4)) ≤ risk g m + risk g s +
      q^2*scale (s-m)*(√π+√π) := by
  have hf : Integrable trial volume := integrable_exp_neg_mul_sq (by norm_num)
  have hu : Integrable bump volume := integrable_exp_neg_mul_sq (by norm_num)
  have hi := (hg.int_risk m).comp_add_right ((s-m)/2)
  have hj := (hg.int_risk s).comp_sub_right ((s-m)/2)
  have ha := hu.comp_sub_right ((s-m)/4)
  have hb := hu.comp_add_right ((s-m)/4)
  have hh : 2*q*(s-m)*(∫ y, trial y) ≤ (∫ y, riskAt g m y) + (∫ y, riskAt g s y) +
      q^2*scale (s-m)*((∫ y, bump y)+(∫ y, bump y)) := by
    rw [← integral_const_mul,← integral_add_right_eq_self (riskAt g m) ((s-m)/2),
      ← integral_sub_right_eq_self (riskAt g s) ((s-m)/2),← integral_add hi hj]
    conv_rhs =>
      rhs
      rhs
      lhs
      rw [← integral_sub_right_eq_self bump ((s-m)/4)]
    conv_rhs =>
      rhs
      rhs
      rhs
      rw [← integral_add_right_eq_self bump ((s-m)/4)]
    have hi' := hi.add hj
    have ha' := (ha.add hb).const_mul (q^2*scale (s-m))
    simp only [Pi.add_def] at hi' ha'
    rw [← integral_add ha hb,← integral_const_mul,← integral_add hi' ha']
    exact integral_mono (hf.const_mul _) ((hi.add hj).add ((ha.add hb).const_mul _)) (point g m s q)
  unfold trial bump at hh
  rw [integral_gaussian,integral_gaussian,div_one] at hh
  exact hh

end Equal

theorem Estimator.equal_weight {g : ℝ → ℝ} (hg : Estimator g) (m s : ℝ) :
    (√2/3)*(s-m)^2*exp (-(3*(s-m)^2/16)) ≤ risk g m + risk g s := by
  have h := Equal.integrated hg m s ((s-m)*√(π/(3/4))/(2*Equal.scale (s-m)*√π))
  have hp : 0 < Equal.scale (s-m) := by unfold Equal.scale; positivity
  have ht : 0 < √π := by positivity
  have hq : (s-m)^2*π*2 ≤ (risk g m + risk g s)*(3*Equal.scale (s-m)*√π) := by
    field_simp at h
    rw [sq_sqrt (by positivity)] at h
    linarith only [h]
  unfold Equal.scale at hq
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hq
  rw [exp_neg]
  have hpi := Real.pi_pos
  have hroot : 0 < √(2:ℝ) := by positivity
  field_simp
  have hq' : (s-m)^2*2 ≤ (risk g m+risk g s)*(3*√2*exp (3*(s-m)^2/16)) := by
    apply le_of_mul_le_mul_right _ hpi
    rw [show (risk g m+risk g s)*(3*√2*exp (3*(s-m)^2/16))*π =
      (risk g m+risk g s)*(3*(√2*√π*exp (3*(s-m)^2/16))*√π) by
       linear_combination -(risk g m+risk g s)*3*√2*exp (3*(s-m)^2/16) * (Real.sq_sqrt pi_pos.le)]
    linarith only [hq]
  apply le_of_mul_le_mul_left _ hroot
  linarith only [hq',congrArg (fun x => x*(s-m)^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

end AppendixA

namespace AppendixA
open Real

theorem binary_lower {g : ℝ → ℝ} (hg : Estimator g) (m s u : ℝ)
    (hn : 0 < u) (hl : u ≤ |s-m|) (hu : |s-m| ≤ 2.15) :
    0.471*u^2*(1+(-(3*u^2/16))+(-(3*u^2/16))^2/2+(-(3*u^2/16))^3/6) ≤
      risk g m + risk g s := by
  have hs : 0.471 ≤ √2/3 := by
    have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [sqrt_nonneg (2:ℝ)]
  have hd := pow_le_pow_left₀ hn.le hl 2
  have hd' := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hd hd'
  have he : u^2*exp (-(3*u^2/16)) ≤ (s-m)^2*exp (-(3*(s-m)^2/16)) := by
    let v := -(3*(s-m)^2/16) + 3*u^2/16
    have ht : u^2 ≤ (s-m)^2*exp v := by
      have hu' := mul_nonneg (show 0 ≤ 16-3*(s-m)^2 by linarith) (sub_nonneg.mpr hd)
      unfold v
      linarith only [hu',mul_le_mul_of_nonneg_left
        (add_one_le_exp (-(3*(s-m)^2/16) + 3*u^2/16)) (sq_nonneg (s-m))]
    have hx := mul_le_mul_of_nonneg_right ht (exp_pos (-(3*u^2/16))).le
    rwa [mul_assoc,← exp_add,show v + -(3*u^2/16) = -(3*(s-m)^2/16) by unfold v; ring] at hx
  refine le_trans (mul_le_mul_of_nonneg_left (exp_three _) (by positivity : 0 ≤ 0.471*u^2)) ?_
  refine le_trans ?_ (hg.equal_weight m s)
  rw [mul_assoc,mul_assoc (√2/3)]
  exact mul_le_mul hs he (by positivity) (by positivity)

theorem Estimator.short_error {g : ℝ → ℝ} (hg : Estimator g) {m s : ℝ}
    (hl : 1.5 ≤ |s-m|) (hu : |s-m| ≤ 2.15) : 0.688 < risk g m + risk g s := by
  exact lt_of_lt_of_le (by norm_num) (binary_lower hg m s 1.5 (by norm_num) hl hu)

theorem Estimator.type2_error {g : ℝ → ℝ} (hg : Estimator g) {m s : ℝ}
    (hl : 1.8 ≤ |s-m|) (hu : |s-m| ≤ 2.15) : 0.82 < risk g m + risk g s := by
  exact lt_of_lt_of_le (by norm_num) (binary_lower hg m s 1.8 (by norm_num) hl hu)
#print axioms Estimator.type2_error
end AppendixA
