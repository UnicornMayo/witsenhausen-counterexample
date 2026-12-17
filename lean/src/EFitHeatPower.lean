import EOddsPieces
import EFitCones

/-! Gaussian moment recursion for the analytic input to the two-variable
comparison. Here L is the signed log mass ratio. -/
noncomputable section
namespace AppendixE.Fit.Heat
open Real MeasureTheory Filter Topology AppendixA Odds.Arc End.Heat
set_option maxHeartbeats 2700000
set_option maxRecDepth 8000

def m (d : ℝ) (i : ℕ) (L : ℝ) := ∫ y, y^i*w d L y

theorem int_m (d L : ℝ) (i : ℕ) : Integrable (fun y => y^i*w d L y) volume := by
  apply (Free.integ i).mono ((continuous_id'.pow i).mul (w_cont d L)).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply,Pi.pow_apply,Free.basis,norm_mul,Real.norm_eq_abs,abs_of_pos (phi_pos x)]
  exact mul_le_mul_of_nonneg_left (Wabs d L x).1 (abs_nonneg _)

theorem int_m₁ (d L : ℝ) (i : ℕ) : Integrable (fun y => y^i*w₁ d L y) volume := by
  have ht : Continuous (w₁ d L) := by
    have hh := w_cont d L;unfold w₁ frac End.Heat.ratio;fun_prop (disch:=intro;positivity)
  apply (Free.integ i).mono ((continuous_id'.pow i).mul ht).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply,Pi.pow_apply,Free.basis,norm_mul,Real.norm_eq_abs,abs_of_pos (phi_pos x)]
  exact mul_le_mul_of_nonneg_left (Wabs d L x).2.1 (abs_nonneg _)

theorem limit_m (d L : ℝ) (i : ℕ) :
    Tendsto (fun y => y^i*w d L y) (cocompact ℝ) (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun y => ‖Free.basis i y‖) _ (by simpa using (Free.vanish i).norm)
  filter_upwards with x
  simp only [Free.basis,norm_mul,Real.norm_eq_abs,abs_of_pos (phi_pos x)]
  exact mul_le_mul_of_nonneg_left (Wabs d L x).1 (abs_nonneg _)

theorem natural (d L : ℝ) (i : ℕ) :
    HasDerivAt (m d i) (∫ y, y^i*w₁ d L y) L :=
  (log_two (p:=fun y => y^i) (by fun_prop) (Free.integ i) d L).first

theorem recurrence {d : ℝ} (hd : 0 < d) (L : ℝ) (i : ℕ) :
    HasDerivAt (m d i) ((i*m d (i-1) L-m d (i+1) L)/d) L := by
  let f := fun y => y^i*w d L y
  let g := fun y => i*(y^(i-1)*w d L y)-y^(i+1)*w d L y-d*(y^i*w₁ d L y)
  have h (x : ℝ) : HasDerivAt f (g x) x := by
    refine (((hasDerivAt_id' x).pow i).mul (dw d L x)).congr_deriv ?_
    unfold g score w₁ frac;rw [pow_succ,Pi.pow_apply];ring
  have hi : Integrable (fun y => i*(y^(i-1)*w d L y)-y^(i+1)*w d L y) volume := ((int_m d L (i-1)).const_mul (i:ℝ)).sub (int_m d L (i+1))
  have hj := (int_m₁ d L i).const_mul d
  have hv := integral_of_hasDerivAt_of_tendsto h (hi.sub hj)
    ((limit_m d L i).mono_left atBot_le_cocompact)
    ((limit_m d L i).mono_left atTop_le_cocompact)
  unfold g at hv
  rw [integral_sub hi hj,integral_sub ((int_m d L (i-1)).const_mul _) (int_m d L _),
    integral_const_mul,integral_const_mul] at hv
  apply (natural d L i).congr_deriv
  rw [eq_div_iff hd.ne']
  unfold m;linarith only [hv]

def U (d L : ℝ) := exp (-L/2-d^2/8)
theorem U_pos (d L : ℝ) : 0 < U d L := exp_pos _
theorem U_deriv (d L : ℝ) : HasDerivAt (U d) (-U d L/2) L := by
  refine (((((hasDerivAt_id' L).neg.div_const 2).sub_const (d^2/8)).exp)).congr_deriv ?_
  unfold U;rw [Pi.neg_apply];ring

def heat₀ (d L : ℝ) := ∫ x, phi x*Mixture.K (d*x-L)
theorem translated (d L x : ℝ) :
    w d L (x+d/2) = U d L * (phi x*Mixture.K (d*x-L)) := by
  have he : phi (x+d/2) = phi x * exp (-(d*x)/2-d^2/8) := by
    rw [phi,phi,div_mul_eq_mul_div,←exp_add];ring_nf
  have ha : exp (-(d*x)/2-d^2/8)*exp ((d*x-L)/2) = U d L := by
    rw [←exp_add,U];ring_nf
  have hb : exp (-(d*x)/2-d^2/8)*exp (-((d*x-L)/2)) = U d L*exp (L-d*x) := by
    rw [←exp_add,U,←exp_add];ring_nf
  have hh : 0 < 2*cosh ((d*x-L)/2) := mul_pos (by norm_num) (cosh_pos _)
  rw [w,he,End.Heat.ratio,add_sub_cancel_right,Mixture.K,←div_eq_mul_inv,
    ←mul_div_assoc,div_eq_div_iff (by positivity) hh.ne',cosh_eq]
  linarith only [congrArg (fun v => phi x*v) ha,congrArg (fun v => phi x*v) hb]

theorem m0 (d L : ℝ) : m d 0 L = U d L*heat₀ d L := by
  simp only [m,pow_zero,one_mul,heat₀]
  rw [←integral_add_right_eq_self (w d L) (d/2)]
  simp_rw [translated,integral_const_mul]

#print axioms recurrence
#print axioms m0
end AppendixE.Fit.Heat
