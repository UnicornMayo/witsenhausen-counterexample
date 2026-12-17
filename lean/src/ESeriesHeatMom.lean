import ESeriesBase
import AFreeMoments
import ARisk

/-! Absolute Gaussian moments and the single-step ratio estimate. -/
noncomputable section
namespace AppendixE.Series
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

theorem mu_int (n : ℕ) : Integrable (fun y => phi y * |y|^n) volume := by
  apply (Free.integ n).abs.congr
  filter_upwards with y
  simp only [Free.basis,abs_mul,abs_pow,abs_of_pos (phi_pos y),mul_comm]

theorem mu_nn (n : ℕ) : 0 ≤ μ n :=
  integral_nonneg fun y => mul_nonneg (phi_pos y).le (by positivity)

theorem mu_half (n : ℕ) : μ n = 2*(∫ t in Ioi (0:ℝ), Free.basis n t) := by
  rw [←integral_comp_abs]
  exact integral_congr_ae (.of_forall fun y => by simp [Free.basis,phi,mul_comm])

theorem mu_zero : μ 0 = 1 := by simp [μ,phi_integral]

theorem mu_one : μ 1 = √(2/π) := by
  have hd (x : ℝ) (_ : x ∈ Ici (0:ℝ)) : HasDerivAt (-phi) (Free.basis 1 x) x := by
    simpa [Free.basis] using (Free.dphi x).neg
  have ht : Tendsto (-phi) atTop (𝓝 0) := by
    change Tendsto (fun x => -phi x) atTop (𝓝 0)
    simpa [Free.basis] using ((Free.vanish 0).mono_left atTop_le_cocompact).neg
  rw [mu_half,integral_Ioi_of_hasDerivAt_of_tendsto' hd (Free.integ 1).integrableOn ht]
  rw [Pi.neg_apply,zero_sub,neg_neg,phi]
  norm_num only [zero_pow,neg_zero,zero_div,exp_zero]
  rw [←sq_eq_sq₀ (by positivity) (by positivity),sq_sqrt (by positivity)]
  field_simp
  rw [sq_sqrt (by positivity)]

theorem mu_step (n : ℕ) : μ (n+2) = ((n:ℝ)+1)*μ n := by
  have hd (x : ℝ) (_ : x ∈ Ici (0:ℝ)) : HasDerivAt (Free.basis (n+1))
      (((n:ℝ)+1)*Free.basis n x-Free.basis (n+2) x) x := by
    convert ((hasDerivAt_id' x).pow (n+1)).mul (Free.dphi x) using 1 <;> try rfl
    simp [Free.basis,pow_succ]
    ring
  have hh := (Free.integ n).const_mul ((n:ℝ)+1)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (hh.sub (Free.integ (n+2))).integrableOn
    ((Free.vanish (n+1)).mono_left atTop_le_cocompact)
  rw [integral_sub hh.integrableOn (Free.integ _).integrableOn,integral_const_mul,
    show Free.basis (n+1) 0=0 by simp [Free.basis]] at h
  rw [mu_half,mu_half]
  linarith only [h]

theorem mu_ratio (n : ℕ) : μ (n+1) ≤ √((n:ℝ)+1)*μ n := by
  let s := √((n:ℝ)+1)
  have hp : 0 < s := by unfold s;positivity
  have he : s^2=(n:ℝ)+1 := sq_sqrt (by positivity)
  have h : 2*s*μ (n+1) ≤ μ (n+2)+s^2*μ n := by
    unfold μ
    rw [←integral_const_mul,←integral_const_mul,
      ←integral_add (mu_int _) ((mu_int _).const_mul _)]
    apply integral_mono ((mu_int _).const_mul _) ((mu_int _).add ((mu_int _).const_mul _))
    intro x
    simp only [Pi.add_apply,pow_succ,pow_zero,one_mul]
    linarith only [mul_nonneg (mul_nonneg (phi_pos x).le (pow_nonneg (abs_nonneg x) n))
      (sq_nonneg (|x|-s))]
  rw [mu_step,←he] at h
  apply le_of_mul_le_mul_left _ hp
  change s*_ ≤ s*(s*_)
  linarith only [h]

theorem center_eq {d : ℝ} (hd : 0 < d) (L : ℝ) (n : ℕ) :
    center d L n = d^(n+1)*heat d L n := by
  let F (y : ℝ) := phi y*H n y*Space.K (d*y-L)
  have he (t : ℝ) : Space.K t * ψ n ((t+L)/d) = F (d⁻¹*(t+L)) := by
    unfold F ψ
    rw [inv_mul_eq_div,mul_div_cancel₀ _ hd.ne',add_sub_cancel_right,mul_comm]
  simp_rw [center,he]
  rw [integral_add_right_eq_self (fun t => F (d⁻¹*t)),Measure.integral_comp_mul_left,
    inv_inv,abs_of_pos hd,smul_eq_mul,heat,pow_succ]
  unfold F
  field_simp

#print axioms center_eq
#print axioms mu_ratio
end AppendixE.Series
