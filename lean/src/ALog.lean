import ALogBound

/-! The logarithmic integral lemma and its Gaussian corollary.
The coordinate facts are those for the stationary comparison, centered at r. -/
noncomputable section
namespace AppendixA.LogIntegral
open Real MeasureTheory Set Stationary
set_option maxHeartbeats 1500000

theorem translation_integral {a r : ℝ} (ha : 0 ≤ a) (hr : 1/2 ≤ r) :
    (∀ z, 0 < q a z) ∧ Integrable (fun z : ℝ => 1/q a z) ∧
    Integrable (fun z : ℝ => √(r+z)/q a z) ∧
    (∫ z, √(r+z)/q a z) ≤ √r * I a ∧ (a+3/4)*I a^2 < 3.12 :=
  ⟨q_pos ha,q_integrable ha,(weighted ha hr).1,(weighted ha hr).2,bound ha⟩

variable {r K : ℝ}

theorem q_factor (r K y : ℝ) :
    q (r-K) (coord r y) = exp (coord r y) * Stationary.M r K y := by
  have he : exp (-coord r y) = exp (coord r y) * exp (2*(r-y^2/2)) := by
    rw [← exp_add]
    congr 1
    unfold coord
    ring
  rw [q,he,Stationary.M,show r-K+coord r y = y^2/2-K by unfold coord; ring]
  ring

theorem M_pos (ha : 0 ≤ r-K) (y : ℝ) : 0 < Stationary.M r K y := by
  have h := q_pos ha (coord r y)
  rw [q_factor] at h
  exact pos_of_mul_pos_right h (exp_pos _).le

lemma W_eq (r K : ℝ) {y : ℝ} (hy : 0 < y) :
    |y| • (exp (-r) / √π * weightedFn r (r-K) (coord r y)) = W r K y := by
  have hsqrt : √(r+coord r y) = y/√2 := by
    rw [show r+coord r y = y^2/2 by unfold coord; ring,sqrt_div (by positivity),sqrt_sq hy.le]
  have he : exp (-r) = exp (-y^2/2) * exp (coord r y) := by
    rw [← exp_add]; congr 1
    unfold coord; ring
  rw [smul_eq_mul,abs_of_pos hy,weightedFn,hsqrt,q_factor,he,W,sqrt_mul (by norm_num)]
  field_simp

theorem gaussian_eq (ha : 0 ≤ r-K) (hr : 1/2 ≤ r) :
    Integrable (W r K) ∧
    (∫ y, W r K y) = 2 * (exp (-r) / √π * ∫ z, weightedFn r (r-K) z) := by
  let g := fun z => exp (-r) / √π * weightedFn r (r-K) z
  have hg : Integrable g := (weighted ha hr).1.const_mul _
  have hpoint : EqOn (fun y => |y| • g (coord r y)) (W r K) (Ioi 0) :=
    fun _ h => W_eq r K (mem_Ioi.mp h)
  have hp := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (coord_deriv r) (coord_inj r) g).mp hg.integrableOn
  obtain ⟨hw,he⟩ := even_int (f:=W r K) (fun x => by simp only [W,Stationary.M,neg_sq])
    (hp.congr_fun hpoint measurableSet_Ioi)
  have hz : ∫ z in coord r '' Ioi 0, g z = ∫ z, g z := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by
      simp [g,weightedFn,sqrt_eq_zero_of_nonpos (coord_outside h)]
  refine ⟨hw,?_⟩
  rw [he,← setIntegral_congr_fun measurableSet_Ioi hpoint, ←
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (coord_deriv r) (coord_inj r) g, hz]
  unfold g
  rw [integral_const_mul]

theorem gaussian (ha : 0 ≤ r-K) (hr : 1/2 ≤ r) :
    Integrable (W r K) ∧
    (∫ y, W r K y) ≤ 2 * (exp (-r) / √π * (√r * I (r-K))) := by
  obtain ⟨hi,he⟩ := gaussian_eq ha hr
  refine ⟨hi,?_⟩
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (weighted ha hr).2 (by positivity)) (by norm_num)

#print axioms translation_integral
#print axioms I_pos
#print axioms q_integrable
#print axioms q_pos
#print axioms M_pos
#print axioms gaussian
end AppendixA.LogIntegral
