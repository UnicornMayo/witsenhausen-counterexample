import ESeriesFourier
import ADeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Lemma 4.6. The exact curvature constant at every frequency.
The cosine transform of the standard Gaussian and the one-sided
Laplace transform compute the same absolutely convergent integral. -/
noncomputable section
namespace MainPaper.Separation
open MeasureTheory Real AppendixA AppendixE.Series Set
set_option maxHeartbeats 2100000

def moment (j : ℕ) (χ : ℝ) := ∫ t in Ioi (0:ℝ), t^j * exp (-χ*t-t^2/2)
def constant (l : ℝ) := -2 + 4*√(l-1)*moment 0 (√(l-1))

lemma cosine (t : ℝ) : (∫ y, phi y * cos (y*t)) = exp (-t^2/2) := by
  let F := fun y => (phi y:ℂ)*Complex.exp (-pole y*t)
  have hi : Integrable F volume := by
    apply Integrable.mono' Tail.int_phi
    · exact (show Continuous F by unfold F phi pole; fun_prop).aestronglyMeasurable
    refine .of_forall fun y => ?_
    simp [F,pole,Complex.norm_exp,abs_of_pos (phi_pos y)]
  have he (y : ℝ) : phi y*cos (y*t) = RCLike.re (F y) := by
    rw [RCLike.re_to_complex]
    simp [F,pole,Complex.exp_re]
  simp_rw [he]
  rw [integral_re hi,RCLike.re_to_complex]
  unfold F
  rw [gaussian,Complex.ofReal_re]

lemma laplace {χ : ℝ} (hχ : 0 < χ) (y : ℝ) :
    (∫ t in Ioi (0:ℝ), exp (-χ*t) * cos (y*t)) = χ/(χ^2+y^2) := by
  let a : ℂ := ⟨-χ,y⟩
  have ha : a.re < 0 := neg_lt_zero.mpr hχ
  have he (t : ℝ) : exp (-χ*t)*cos (y*t) = RCLike.re (Complex.exp (a*t)) := by
    rw [RCLike.re_to_complex,Complex.exp_re,Complex.mul_re,Complex.mul_im]
    simp [a]
  simp_rw [he]
  rw [integral_re (integrableOn_exp_mul_complex_Ioi ha _),
    integral_exp_mul_complex_Ioi ha,RCLike.re_to_complex]
  simp [Complex.div_re,Complex.normSq_apply,a,pow_two]

lemma identity {χ : ℝ} (hχ : 0 < χ) :
    moment 0 χ = ∫ y, (χ/(χ^2+y^2))*phi y := by
  let F := fun (p : ℝ × ℝ) => exp (-χ*p.1) * cos (p.2*p.1) * phi p.2
  have h1 : Integrable (fun t => exp (-χ*t)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hχ) _
  have hi : Integrable F ((volume.restrict (Ioi 0)).prod volume) := by
    refine (h1.mul_prod Tail.int_phi).mono' ?_ ?_
    · exact (show Continuous F by unfold F phi; fun_prop).aestronglyMeasurable
    refine .of_forall fun p => ?_
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (phi_pos _),abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)) (phi_pos _).le
  have h := integral_integral_swap (f:=fun t y => F (t,y)) hi
  have he (t : ℝ) : (∫ y, F (t,y)) = exp (-χ*t-t^2/2) := by
    unfold F
    simp only
    simp_rw [mul_assoc, mul_comm (cos _)]
    rw [integral_const_mul,cosine,sub_eq_add_neg,exp_add,neg_div]
  have hf (y : ℝ) : (∫ t in Ioi (0:ℝ), F (t,y)) = χ/(χ^2+y^2)*phi y := by
    unfold F
    simp only
    rw [integral_mul_const,laplace hχ]
  simpa only [he,hf,moment,pow_zero,one_mul] using h

lemma ratio_int {χ : ℝ} (hχ : 0 < χ) :
    Integrable (fun y => χ/(χ^2+y^2)*phi y) volume := by
  apply (Tail.int_phi.const_mul (χ/χ^2)).mono'
  · exact (show Continuous (fun y => χ/(χ^2+y^2)*phi y) by
      unfold phi; fun_prop (disch:=intros; positivity)).aestronglyMeasurable
  refine .of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (by positivity) (phi_pos _))]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hχ.le (by positivity)
    (le_add_of_nonneg_right (sq_nonneg y))) (phi_pos _).le

lemma square {χ : ℝ} (hχ : 0 < χ) (x y : ℝ) :
    -2 + 4*χ*(χ/(χ^2+y^2)) ≤ (y^2-1)*x^2 - 4*y*x + 2 + (χ^2+1)*x^2 := by
  rw [← mul_div_assoc,add_div' _ _ _ (by positivity : 0 < χ^2+y^2).ne',
    div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg ((χ^2+y^2)*x-2*y)]

theorem curvature {l : ℝ} (hl : 1 < l) {g : ℝ → ℝ} (hg : Estimator g) (s : ℝ) :
    constant l ≤ curve g s + l*risk g s := by
  let χ := √(l-1)
  have hχ : 0 < χ := sqrt_pos.mpr (sub_pos.mpr hl)
  have he : χ^2+1 = l := by unfold χ; rw [sq_sqrt (by linarith)]; ring
  let w := fun y => χ/(χ^2+y^2)*phi y
  have hi : Integrable w volume := ratio_int hχ
  have hc : constant l = ∫ y, (-2)*phi y + 4*χ*w y := by
    rw [constant,integral_add (Tail.int_phi.const_mul _) (hi.const_mul _),
      integral_const_mul,integral_const_mul,phi_integral,mul_one,identity hχ]
  rw [hc,curve,risk,← integral_const_mul,← integral_add (hg.int_curve s)
    ((hg.int_risk s).const_mul _)]
  refine integral_mono ((Tail.int_phi.const_mul _).add (hi.const_mul _))
    ((hg.int_curve s).add ((hg.int_risk s).const_mul _)) (fun y => ?_)
  have h := square hχ (err g s y) y
  rw [he] at h
  unfold curveAt riskAt w
  linarith only [mul_le_mul_of_nonneg_right h (phi_pos y).le]

theorem second {l : ℝ} (hl : 1 < l) {g : ℝ → ℝ} (hg : Estimator g) (s : ℝ) :
    constant l ≤ deriv (deriv (risk g)) s + l*risk g s := by
  rw [show deriv (risk g) = AppendixA.slope g from funext fun t => (hg.risk_diff t).deriv,
    (hg.slope_diff s).deriv]
  exact curvature hl hg s

#print axioms identity
#print axioms second
end MainPaper.Separation
