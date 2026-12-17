import FEvExpansion
import FEvFourier

/-! Appendix F.2. Intermediate identities for the Gaussian derivatives,
the kernel transform on its full strip and the residual transform. -/
noncomputable section
namespace AppendixF.Even
open Real MeasureTheory Set Filter Topology AppendixA AppendixE AppendixE.Series
open AppendixE.Series.Thermal
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

theorem kernel_cosh (t : ℝ) : Space.K t = (2*cosh (t/2))⁻¹ :=
  Fit.Heat.kernel_eq t

theorem G_gaussian {d : ℝ} (hd : 0 < d) (L : ℝ) :
    G d L = (∫ t, Space.K t * phi ((L+t)/d))/d := by
  rw [G_integral hd]
  simp only [Series.center,ψ,H,mul_one,add_comm L]

theorem gaussian_deriv (j : ℕ) :
    iteratedDeriv j phi = fun x => (-1:ℝ)^j * ψ j x := by
  induction j with
  | zero => simp [ψ,H]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    refine (((dpsi j x).const_mul ((-1:ℝ)^j)).congr_deriv ?_).deriv
    rw [pow_succ]
    ring

theorem gaussian_bound (j : ℕ) (x : ℝ) :
    |iteratedDeriv j phi x| ≤ phi 0 * μ j := by
  rw [gaussian_deriv]
  simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using psi_bound j x

theorem transform_kernel {u : ℝ} (hu : |u| < 1/2) :
    (∫ t, Space.K t * exp (u*t)) = π/cos (π*u) :=
  K_mgf (abs_lt.mp hu).1 (abs_lt.mp hu).2

theorem transform_integrability {u : ℝ} (hu : |u| < 1/2) :
    Integrable (fun t => lap (1/2) t * exp (u*t)) volume ∧
    Integrable (fun t => Space.K t * exp (u*t)) volume := by
  have h : Integrable (fun t => lap (1/2) t * exp (u*t)) volume := by
    apply Integrable.mono' (lap_int (sub_pos.mpr hu))
      (show Continuous (fun t => lap (1/2) t * exp (u*t)) by unfold lap;fun_prop).aestronglyMeasurable
    refine .of_forall fun t => ?_
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (lap_pos _ _) (exp_pos _)),lap,
      ←exp_add,lap,exp_le_exp]
    linarith only [(le_abs_self (u*t)).trans_eq (abs_mul u t)]
  refine ⟨h,Integrable.mono' h ?_ ?_⟩
  · exact (Space.K_cont.mul (continuous_id'.const_mul u).rexp).aestronglyMeasurable
  refine .of_forall fun t => ?_
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (Space.K_pos _) (exp_pos _))]
  exact mul_le_mul_of_nonneg_right (lap_bound t) (exp_pos _).le

theorem transform_lap {u : ℝ} (hu : |u| < 1/2) :
    (∫ t, lap (1/2) t * exp (u*t)) = 1/(1/4-u^2) := by
  have hp : 0 < 1/2+u := by linarith only [(abs_lt.mp hu).1]
  have hm : 0 < 1/2-u := by linarith only [(abs_lt.mp hu).2]
  have h₁ : (∫ t in Ioi (0:ℝ), lap (1/2) t * exp (u*t)) = 1/(1/2-u) := by
    rw [←neg_div_neg_eq _ (1/2-u)]
    have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hm) 0
    rw [mul_zero,exp_zero] at h
    rw [←h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [lap,abs_of_pos (show 0 < t from ht),←exp_add];congr 1;ring
  have h₂ : (∫ t in Iic (0:ℝ), lap (1/2) t * exp (u*t)) = 1/(1/2+u) := by
    have h := integral_exp_mul_Iic hp 0
    rw [mul_zero,exp_zero] at h
    rw [←h]
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    rw [lap,abs_of_nonpos (show t ≤ 0 from ht),←exp_add];congr 1;ring
  rw [←integral_add_compl (measurableSet_Ioi (a:=(0:ℝ))) (transform_integrability hu).1,
    compl_Ioi,h₁,h₂,div_add_div _ _ hm.ne' hp.ne']
  congr 1 <;> ring

theorem transform_residual {u : ℝ} (hu : |u| < 1/2) :
    (∫ t, residual t * exp (u*t)) = transform u := by
  have hi := transform_integrability hu
  simp_rw [Thermal.residual,sub_mul]
  rw [integral_sub hi.2 hi.1,transform_kernel hu,transform_lap hu,transform]

#print axioms gaussian_bound
#print axioms transform_residual
end AppendixF.Even
