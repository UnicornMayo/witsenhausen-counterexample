import MStrictBase

/-! A common square-integrable envelope on bounded action intervals.
We integrate a positive Gaussian tilt of the action measure to bound the
observation density from below. No tail moment of the action is needed. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory Real AppendixA AppendixD.Bayes AppendixF MainPaper.Ordered
set_option maxHeartbeats 1800000

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem density_floor (hp : μ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, c * exp (-(5/8)*y^2) ≤ Mix.p μ y := by
  let q := fun x : ℝ => exp (-3*x^2)
  have hq : Integrable q μ := by
    apply (integrable_const 1).mono' (by unfold q; fun_prop)
    refine ae_of_all _ fun x => ?_
    change ‖exp (-3*x^2)‖ ≤ 1
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    linarith only [sq_nonneg x]
  have hpos : 0 < ∫ x, q x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hq,
      Function.support_eq_univ (fun _ => (exp_pos _).ne')]
    exact Mix.mass hp
  refine ⟨phi 0 * ∫ x, q x ∂μ, mul_pos (phi_pos _) hpos, fun y => ?_⟩
  rw [mul_right_comm, ← integral_const_mul]
  apply integral_mono (hq.const_mul _) (lk_int measurable_id y)
  intro x
  change phi 0 * exp (-(5/8)*y^2) * exp (-3*x^2) ≤ phi (y-x)
  rw [phi_shift (y-x), mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [sq_nonneg (y + 4*x), sq_nonneg x])) (phi_pos _).le

def env (y : ℝ) := exp (-(3/8)*y^2)

theorem obs_integrable_iff (hp : μ ≠ 0) (f : ℝ → ℝ) :
    Integrable f (obs μ) ↔ Integrable (fun y => (Mix.p μ y)⁻¹ * f y) volume := by
  have hm : Measurable (fun y => (Mix.p μ y)⁻¹) := (p_meas μ).inv
  rw [obs, integrable_withDensity_iff_integrable_smul'
    hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (Mix.p_pos hp _).le), smul_eq_mul]

theorem env_mem (hp : μ ≠ 0) : MemLp env 2 (obs μ) := by
  obtain ⟨c,hc,hfloor⟩ := density_floor hp
  rw [memLp_two_iff_integrable_sq (by unfold env; fun_prop), obs_integrable_iff hp]
  have hm := p_meas μ
  apply ((integrable_exp_neg_mul_sq (b:=1/8) (by norm_num)).const_mul c⁻¹).mono_nonneg
    (by unfold env; fun_prop) (ae_of_all _ fun y =>
      mul_nonneg (inv_nonneg.mpr (Mix.p_pos hp y).le) (sq_nonneg _))
  refine ae_of_all _ fun y => ?_
  change (Mix.p μ y)⁻¹ * (exp (-(3/8)*y^2))^2 ≤ c⁻¹ * exp (-(1/8)*y^2)
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_le_div_iff₀ (Mix.p_pos hp y) hc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hfloor y) (exp_pos _).le)
  rw [sq, mul_left_comm (exp (-(1/8)*y^2)), ← exp_add, ← exp_add, mul_comm]
  exact le_of_eq (by ring_nf)

private theorem absorb_poly {M D s : ℝ} (hs : |s| ≤ M) (y : ℝ) :
    (1 + (D * (1 + |y|))^2) * phi (y-s) ≤
      ((1 + 2*D^2) * 16 * phi 0 * exp (4*M^2)) * env y := by
  have h₁ : 1 + (D*(1 + |y|))^2 ≤ (1 + 2*D^2) * (16*exp (y^2/16)) := by
    have ha : (1 + |y|)^2 ≤ 2 * (1+y^2) := by
      linarith only [sq_nonneg (1 - |y|), sq_abs y]
    have hb : 1+y^2 ≤ 16*exp (y^2/16) := by linarith only [add_one_le_exp (y^2/16)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 + 2*D^2))
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg D), sq_nonneg y]
  have h₂ : exp (y^2/16) * exp (-((y-s)^2)/2) ≤ exp (4*M^2) * env y := by
    rw [env, ← exp_add, ← exp_add, exp_le_exp]
    have hs₂ : s^2 ≤ M^2 := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
    linarith only [sq_nonneg (y-8*s), hs₂, sq_nonneg s]
  apply le_trans (mul_le_mul_of_nonneg_right h₁ (phi_pos _).le)
  rw [phi_shift (y-s)]
  calc
    _ = (1 + 2*D^2) * 16 * phi 0 * (exp (y^2/16) * exp (-((y-s)^2)/2)) := by ring
    _ ≤ _ := by rw [mul_assoc _ (exp _) (env _)]; exact mul_le_mul_of_nonneg_left h₂
                   (mul_nonneg (by positivity) (phi_pos _).le)

theorem kernel_bound (hp : μ ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ b : ℝ → ℝ, MemLp b 2 (obs μ) ∧ ∀ s : ℝ, |s| ≤ M → ∀ y : ℝ,
      ‖K μ s y‖ ≤ b y ∧ ‖K' μ s y‖ ≤ b y ∧
      ‖phi (y-s)‖ ≤ b y ∧ ‖Mix.g μ y * phi (y-s)‖ ≤ b y := by
  obtain ⟨G,hG,hg⟩ := (Mix.estimator hp).growth
  let D := M + G + 1
  let C := (1 + 2*D^2) * 16 * phi 0 * exp (4*M^2)
  refine ⟨fun y => C * env y, (env_mem hp).const_mul C, fun s hs y => ?_⟩
  let Z := D * (1+|y|)
  have hz : 0 ≤ Z := by unfold Z D; positivity
  have hgz : |Mix.g μ y| ≤ Z := by
    unfold Z D
    exact (hg y).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hsz : |s - Mix.g μ y| ≤ Z := by
    unfold Z D
    linarith only [abs_sub s (Mix.g μ y), hs, hg y, mul_nonneg hM (abs_nonneg y), abs_nonneg y]
  have hyz : |y-s| ≤ Z := by
    unfold Z D
    linarith only [abs_sub y s, hs, mul_nonneg hM (abs_nonneg y), hG,
      mul_nonneg hG (abs_nonneg y)]
  have hzz : Z ≤ 1+Z^2 := by linarith only [sq_nonneg (1-Z), hz]
  have hbound (P : ℝ) (hP : |P| ≤ 1 + Z^2) : ‖P * phi (y-s)‖ ≤ C * env y := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (phi_pos _)]
    exact (mul_le_mul_of_nonneg_right hP (phi_pos _).le).trans (absorb_poly (D:=D) hs y)
  refine ⟨hbound _ (hsz.trans hzz), hbound _ ?_, ?_, hbound _ (hgz.trans hzz)⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, sq]
    exact add_le_add le_rfl (mul_le_mul hsz hyz (abs_nonneg _) hz)
  simpa only [one_mul] using hbound 1 (by rw [abs_one]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem K_meas (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) : Measurable (K μ s) := by
  have := g_meas μ
  unfold K phi
  fun_prop

theorem K'_meas (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) : Measurable (K' μ s) := by
  have := g_meas μ
  unfold K' phi
  fun_prop

theorem K_mem (hp : μ ≠ 0) (s : ℝ) : MemLp (K μ s) 2 (obs μ) := by
  obtain ⟨b,hb,h⟩ := kernel_bound hp (abs_nonneg s)
  exact hb.mono' (K_meas μ s).aestronglyMeasurable (ae_of_all _ fun y => (h s le_rfl y).1)

theorem K'_mem (hp : μ ≠ 0) (s : ℝ) : MemLp (K' μ s) 2 (obs μ) := by
  obtain ⟨b,hb,h⟩ := kernel_bound hp (abs_nonneg s)
  exact hb.mono' (K'_meas μ s).aestronglyMeasurable (ae_of_all _ fun y => (h s le_rfl y).2.1)

def kernel (hp : μ ≠ 0) (s : ℝ) : Hilb μ := (K_mem hp s).toLp _
def kernel' (hp : μ ≠ 0) (s : ℝ) : Hilb μ := (K'_mem hp s).toLp _

theorem kernel_ae (hp : μ ≠ 0) (s : ℝ) :
    ⇑(kernel hp s) =ᵐ[obs μ] K μ s := (K_mem hp s).coeFn_toLp

theorem kernel'_ae (hp : μ ≠ 0) (s : ℝ) :
    ⇑(kernel' hp s) =ᵐ[obs μ] K' μ s := (K'_mem hp s).coeFn_toLp

#print axioms density_floor
#print axioms env_mem
#print axioms kernel_bound
#print axioms K_mem
#print axioms K'_mem
#print axioms kernel_ae
#print axioms kernel'_ae
end MainPaper.Strict
