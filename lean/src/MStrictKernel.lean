import MStrictKernelDiff
import DAnalytic

/-! Real analyticity of the scalar functions used in Theorem 3.3. Move
the observation weight inside each Gaussian convolution, then reduce
signed coefficients to two nonnegative ones. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory Real AppendixA AppendixF MainPaper.Ordered
set_option maxHeartbeats 1800000

theorem analytic_gaussian_signed {f : ℝ → ℝ} (hf : Measurable f)
    (hi : ∀ s : ℝ, Integrable (fun y => f y * phi (y-s)) volume) (t : ℝ) :
    AnalyticAt ℝ (fun s => ∫ y, f y * phi (y-s)) t := by
  have h₁ (s : ℝ) : Integrable (fun y => |f y| * phi (y-s)) volume := by
    refine (hi s).abs.congr (ae_of_all _ fun y => ?_)
    simp only [abs_mul, abs_of_pos (phi_pos _)]
  have h₂ (s : ℝ) : Integrable (fun y => (|f y| + f y) * phi (y-s)) volume := by
    simp_rw [add_mul]
    exact (h₁ s).add (hi s)
  have hA := AppendixD.analytic_gaussian (f:=fun y => |f y| + f y) ((continuous_abs.measurable.comp hf).add hf)
    (fun y => by linarith only [neg_le_abs (f y)]) h₂ t
  have hB := AppendixD.analytic_gaussian (f:=fun y => |f y|) (continuous_abs.measurable.comp hf) (fun _ => abs_nonneg _) h₁ t
  have he : (fun s => ∫ y, f y * phi (y-s)) =
      (fun s => ∫ y, (|f y| + f y) * phi (y-s)) - (fun s => ∫ y, |f y| * phi (y-s)) := by
    funext s
    simp only [Pi.sub_apply, add_mul]
    rw [integral_add (h₁ s) (hi s), add_sub_cancel_left]
  rw [he]
  exact hA.sub hB

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem analytic_obs_gaussian (hp : μ ≠ 0) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : ∀ s, Integrable (fun y => f y * phi (y-s)) (obs μ)) (t : ℝ) :
    AnalyticAt ℝ (fun s => ∫ y, f y * phi (y-s) ∂obs μ) t := by
  have hm : Measurable (fun y => (Mix.p μ y)⁻¹) := (p_meas μ).inv
  let F := fun y => (Mix.p μ y)⁻¹ * f y
  have hF : Measurable F := hm.mul hf
  have hI (s : ℝ) : Integrable (fun y => F y * phi (y-s)) volume := by
    simp only [F, mul_assoc]
    exact (obs_integrable_iff hp _).mp (hi s)
  have he : (fun s => ∫ y, f y * phi (y-s) ∂obs μ) =
      (fun s => ∫ y, F y * phi (y-s)) := by
    funext s
    rw [obs, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (Mix.p_pos hp _).le), smul_eq_mul,
      F, mul_assoc]
  rw [he]
  exact analytic_gaussian_signed hF hI t

theorem inner_kernel_analytic (hp : μ ≠ 0) (g : Hilb μ) (s : ℝ) :
    AnalyticAt ℝ (fun t => inner ℝ g (kernel hp t)) s := by
  have hm := (Lp.stronglyMeasurable g).measurable
  have hg := g_meas μ
  have hi (t : ℝ) : Integrable (fun y => g y * phi (y-t)) (obs μ) := by
    obtain ⟨b,hb,h⟩ := kernel_bound hp (abs_nonneg t)
    have hf : MemLp (fun y => phi (y-t)) 2 (obs μ) :=
      hb.mono' (by unfold phi; fun_prop) (ae_of_all _ fun y => (h t le_rfl y).2.2.1)
    exact (Lp.memLp g).integrable_mul hf
  have hj (t : ℝ) : Integrable (fun y => (g y * Mix.g μ y) * phi (y-t)) (obs μ) := by
    obtain ⟨b,hb,h⟩ := kernel_bound hp (abs_nonneg t)
    have hf : MemLp (fun y => Mix.g μ y * phi (y-t)) 2 (obs μ) :=
      hb.mono' (by unfold phi; fun_prop) (ae_of_all _ fun y => (h t le_rfl y).2.2.2)
    simp_rw [mul_assoc]
    exact (Lp.memLp g).integrable_mul hf
  have he : (fun t => inner ℝ g (kernel hp t)) =
      (fun t => t * ∫ y, g y * phi (y-t) ∂obs μ) -
      (fun t => ∫ y, (g y * Mix.g μ y) * phi (y-t) ∂obs μ) := by
    funext t
    rw [inner_kernel hp, Pi.sub_apply, ← integral_const_mul, ← integral_sub ((hi t).const_mul t) (hj t)]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    simp only [K]
    ring
  rw [he]
  exact ((analyticAt_id (z:=s)).mul (analytic_obs_gaussian hp hm hi s)).sub
    (analytic_obs_gaussian hp (hm.mul hg) hj s)

#print axioms analytic_gaussian_signed
#print axioms analytic_obs_gaussian
#print axioms inner_kernel_analytic
end MainPaper.Strict
