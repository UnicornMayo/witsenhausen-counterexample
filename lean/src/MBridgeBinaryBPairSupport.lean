import BMinimum
import MBridgeBinaryBConvexDomain
import MBridgeBinaryBPrekopa

/-!
The two-action support in units of the Gaussian noise. First interpolate
the reciprocal density in observation, separation and log weight. Integrating
by Prékopa gives the two joint log concavity statements for positive separation.
-/
noncomputable section
namespace AppendixB.PairSupport
open MeasureTheory Real AppendixA Binary

def f (r L : ℝ) := pair (fun _ => exp L) r

theorem minimum (r L : ℝ) :
    IsLeast {c : ℝ | ∃ g, Estimator g ∧ c = exp L * risk g 0 + risk g r} (f r L) := by
  have h := pair_minimum (w:=fun _ => exp L) (fun _ => exp_pos _) measurable_const 0 r
  rw [sub_zero] at h
  have he (g : ℝ → ℝ) : (∫ y, exp L * riskAt g 0 y) = exp L * risk g 0 := integral_const_mul _ _
  simp_rw [he] at h
  exact ⟨⟨_,h.1.choose_spec.1,h.1.choose_spec.2.2⟩,by
    rintro _ ⟨g,hg,hg'⟩
    exact h.2 ⟨g,hg,(hg.int_risk 0).const_mul _,hg'⟩⟩

private def k (r L x : ℝ) := ((exp L * phi x)⁻¹ + (phi (x-r))⁻¹)⁻¹

private theorem k_pos (r L x : ℝ) : 0 < k r L x :=
  inv_pos.mpr (add_pos (inv_pos.mpr (mul_pos (exp_pos _) (phi_pos _))) (inv_pos.mpr (phi_pos _)))

private theorem k_cont (r L : ℝ) : Continuous (k r L) := by
  unfold k phi
  fun_prop (disch:=intros; positivity)

private theorem scaled (r L : ℝ) :
    (fun x => r^2 / ((exp L * phi x)⁻¹ + (phi (x-r))⁻¹)) = fun x => r^2 * k r L x := by
  simp only [k,div_eq_mul_inv]

theorem formula (r L : ℝ) :
    f r L = r^2 * ∫ x, exp L * phi x * phi (x-r) / (exp L * phi x + phi (x-r)) := by
  rw [f,pair,scaled,integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have ha := phi_pos x
  have hb := phi_pos (x-r)
  rw [k,show (exp L*phi x)⁻¹ + (phi (x-r))⁻¹ =
      (exp L*phi x + phi (x-r))/(exp L*phi x*phi (x-r)) by field_simp; ring,inv_div]

variable {r s a b : ℝ}

private theorem k_int (hr : 0 < r) (L : ℝ) : Integrable (k r L) volume := by
  have h := pair_int (w:=fun _ => exp L) (fun _ => exp_pos _) measurable_const r
  rw [scaled] at h
  have he : (fun x => r^2 * k r L x / r^2) = k r L := by
    funext x
    exact mul_div_cancel_left₀ _ (by positivity)
  rw [← he]
  exact h.div_const _

private theorem reduced (hr : 0 < r) (L : ℝ) : f r L / r^2 = ∫ x, k r L x := by
  rw [f,pair,scaled,integral_const_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem positive (hr : 0 < r) (L : ℝ) : 0 < f r L := by
  rw [f,pair,scaled,integral_const_mul]
  exact mul_pos (sq_pos_of_pos hr) (Prekopa.mass_pos (k_cont _ _) (k_int hr L) (k_pos _ _))

/- Normalize each reciprocal Gaussian by the exponential of a common
affine parameter u. This makes both terms convex, including their sum. -/
private theorem gaussian (x L u : ℝ) :
    exp u * (exp L * phi x)⁻¹ = √(2*π)*exp (u-L+x^2/2) := by
  rw [phi,show -x^2/2 = -(x^2/2) by ring,exp_neg,exp_add,exp_sub]
  field_simp

private theorem interpolate (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (x y L M u v : ℝ) :
    exp (a*u+b*v) * (exp (a*L+b*M) * phi (a*x+b*y))⁻¹ ≤
    a * (exp u * (exp L * phi x)⁻¹) + b * (exp v * (exp M * phi y)⁻¹) := by
  have hs := perspective_convex zero_lt_one zero_lt_one ha hb hab x y
  simp only [mul_one,hab] at hs
  rw [gaussian,gaussian,gaussian]
  apply le_trans (b:=√(2*π)*(a*exp (u-L+x^2/2)+b*exp (v-M+y^2/2)))
  · exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (by linarith only [hs])).trans
      (exp_mix ha hb hab _ _)) (by positivity)
  exact le_of_eq (by ring)

private theorem k_concave (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (r s L M x y : ℝ) :
    a*log (k r L x) + b*log (k s M y) ≤
    log (k (a*r+b*s) (a*L+b*M) (a*x+b*y)) := by
  have h₁ := interpolate ha hb hab x y L M (log (k r L x)) (log (k s M y))
  have h₂ := interpolate ha hb hab (x-r) (y-s) 0 0 (log (k r L x)) (log (k s M y))
  rw [exp_log (k_pos _ _ _),exp_log (k_pos _ _ _)] at h₁ h₂
  simp only [mul_zero,add_zero,exp_zero,one_mul,show a*(x-r)+b*(y-s) =
    a*x+b*y-(a*r+b*s) by ring] at h₂
  have he (r L x : ℝ) : k r L x * ((exp L*phi x)⁻¹+(phi (x-r))⁻¹) = 1 :=
    inv_mul_cancel₀ (inv_pos.mp (k_pos r L x)).ne'
  apply (le_log_iff_exp_le (k_pos _ _ _)).mpr
  have hp := inv_pos.mp (k_pos (a*r+b*s) (a*L+b*M) (a*x+b*y))
  refine ((le_div_iff₀ hp).mpr ?_).trans_eq (one_div _)
  linarith only [h₁,h₂,congrArg (a * ·) (he r L x),congrArg (b * ·) (he s M y),hab]

theorem reduced_concave (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) (L M : ℝ) :
    a*log (f r L / r^2) + b*log (f s M / s^2) ≤
    log (f (a*r+b*s) (a*L+b*M) / (a*r+b*s)^2) := by
  have hm := mix_pos hr hs ha hb hab
  rw [reduced hr,reduced hs,reduced hm]
  exact prekopa (k_cont _ _) (k_cont _ _) (k_cont _ _) (k_int hr _) (k_int hs _) (k_int hm _)
    (k_pos _ _) (k_pos _ _) (k_pos _ _) ha hb hab (k_concave ha hb hab _ _ _ _)

theorem concave (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) (L M : ℝ) :
    a*log (f r L) + b*log (f s M) ≤ log (f (a*r+b*s) (a*L+b*M)) := by
  have hm := mix_pos hr hs ha hb hab
  have h := reduced_concave hr hs ha hb hab L M
  rw [log_div (positive hr _).ne' (by positivity),log_div (positive hs _).ne' (by positivity),
    log_div (positive hm _).ne' (by positivity),log_pow,log_pow,log_pow] at h
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (show r ∈ Set.Ioi (0:ℝ) from hr) (show s ∈ Set.Ioi (0:ℝ) from hs) ha hb hab
  simp only [smul_eq_mul] at hl
  norm_num at h
  linarith only [h,hl]

#print axioms minimum
#print axioms formula
#print axioms reduced_concave
#print axioms concave
end AppendixB.PairSupport
