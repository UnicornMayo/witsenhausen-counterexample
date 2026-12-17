import EFitLaw

/-! An exact exponential remainder replaces a limiting Hermite expansion. -/
noncomputable section
namespace AppendixE.Fit
open MeasureTheory Filter Topology Real AppendixA
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def weight (k : ℝ) (p : ℝ × ℝ) :=
  phi p.2 * (R' p.1 p.2 ^ 2 + k * R p.1 p.2 ^ 2) / p.1 ^ 4

variable {k : ℝ}
theorem weight_pos (hk : 0 ≤ k) (p : ℝ × ℝ) : 0 ≤ weight k p := by
  have := phi_pos p.2; unfold weight; positivity

theorem weight_int (k t : ℝ) : Integrable (fun x => weight k (t,x)) volume :=
  (residual t k).1.div_const (t^4)

theorem weight_bound (hk : 0 ≤ k) {t : ℝ} (ht : |t| ≤ 0.38) :
    (∫ x, weight k (t,x)) ≤ tailK k * 0.38^2 * t^4 := by
  unfold weight
  simp only [integral_div]
  apply (div_le_div_of_nonneg_right (residual_bound ht hk) (show 0 ≤ t^4 by positivity)).trans
  by_cases h : t = 0
  · simp [h]
  apply (div_le_iff₀ (by positivity : 0 < t^4)).mpr
  have hp : 0 ≤ tailK k := by unfold tailK;positivity
  have hu : t^2 ≤ 0.38^2 := by nlinarith [abs_nonneg t,sq_abs t]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ tailK k*t^8 by positivity)]

theorem weight_meas (k : ℝ) : Measurable (weight k) := by
  unfold weight R' R U V b2 b3 b4 ker phi; fun_prop

private theorem cs_point (hk : 0 ≤ k) (x t L p q : ℝ) :
    2*L*phi x*(p*R' t x + k*q*R t x) ≤
      t^4*(phi x*(p^2+k*q^2))+L^2*weight k (t,x) := by
  by_cases h : t = 0
  · simp [h,R',R,ker,V,U,weight]
  unfold weight
  dsimp only
  rw [← mul_le_mul_iff_left₀ (show 0 < t^4 by positivity)]
  rw [add_mul,mul_assoc (L^2),div_mul_cancel₀ _ (pow_ne_zero _ h)]
  linarith only [mul_nonneg (phi_pos x).le (sq_nonneg (t^4*p-L*R' t x)),
    mul_nonneg (mul_nonneg (phi_pos x).le hk) (sq_nonneg (t^4*q-L*R t x))]

namespace Law
variable (M : Law)

theorem weight_joint (hk : 0 ≤ k) : Integrable (weight k) (M.μ.prod volume) := by
  rw [integrable_prod_iff (weight_meas k).aestronglyMeasurable]
  refine ⟨.of_forall (weight_int k),?_⟩
  simp_rw [Real.norm_of_nonneg (weight_pos hk _)]
  apply (M.int (f:=fun t => tailK k * 0.38^2 * t^4) (by fun_prop)).mono_nonneg
    (weight_meas k).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (.of_forall fun _ => integral_nonneg fun _ => weight_pos hk _)
  exact M.support.mono fun _ ht => weight_bound hk ht

theorem weight_total (hk : 0 ≤ k) :
    (∫ x, (∫ t, weight k (t,x) ∂M.μ)) ≤ tailK k*0.38^2*M.m₄ := by
  rw [←integral_prod_symm _ (M.weight_joint hk),integral_prod _ (M.weight_joint hk),
    m₄,←integral_const_mul]
  exact integral_mono_ae (M.weight_joint hk).integral_prod_left (M.int (by fun_prop))
    (M.support.mono fun _ ht => weight_bound hk ht)

theorem weight_cs (hk : 0 ≤ k) (x : ℝ) (hi : Integrable (fun t => weight k (t,x)) M.μ) :
    phi x*(M.velR x ^ 2 + k * M.rem x ^ 2) ≤ M.m₄ * (∫ t, weight k (t,x) ∂M.μ) := by
  rcases M.p4.eq_or_lt with h|h
  · have hz := (integral_eq_zero_iff_of_nonneg (f:=fun t : ℝ => t^4)
      (fun _ => by positivity) (M.int (by fun_prop))).mp h.symm
    have ha : ∀ᵐ t ∂M.μ, t = 0 := by
      filter_upwards [hz] with t ht
      exact by_contra fun h => pow_ne_zero 4 h ht
    have h₁ : M.velR x = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [ha] with t ht; simp [ht,R',V])
    have h₂ : M.rem x = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [ha] with t ht; simp [ht,R,U,ker])
    simp [h₁,h₂,←h]
  let p := M.velR x
  let q := M.rem x
  have hR := M.int (f:=fun t => R t x) (by unfold R U ker;fun_prop)
  have hR' := M.int (f:=fun t => R' t x) (by unfold R' V ker;fun_prop)
  have hr := integral_mono
    (((hR'.const_mul p).add (hR.const_mul (k*q))).const_mul (2*M.m₄*phi x))
    (((M.int (f:=fun t => t^4) (by fun_prop)).mul_const (phi x*(p^2+k*q^2))).add (hi.const_mul (M.m₄^2)))
    (fun t => cs_point hk x t M.m₄ p q)
  simp only [Pi.add_apply] at hr
  rw [integral_const_mul,integral_add (hR'.const_mul p) (hR.const_mul _),
    integral_const_mul,integral_const_mul,integral_add (M.int (by fun_prop)) (hi.const_mul _),
    integral_mul_const,integral_const_mul] at hr
  change 2*M.m₄*phi x*(p*p+k*q*q) ≤ M.m₄*(phi x*(p^2+k*q^2))+
    M.m₄^2*(∫ t, weight k (t,x) ∂M.μ) at hr
  apply (mul_le_mul_iff_right₀ h).mp
  unfold p q at hr; linarith only [hr]

def omega (k : ℝ) := tailK k*0.38^2*0.071^2

theorem square_bound (hk : 0 ≤ k) :
    Bound (fun x => phi x * (M.velR x ^ 2+k*M.rem x ^ 2)) (omega k*M.ν^2) := by
  have hc : Continuous (fun x => phi x * (M.velR x ^ 2+k*M.rem x ^ 2)) :=
    (continuous_iff_continuousAt.mpr (fun x => (Free.dphi x).continuousAt)).mul
      ((M.cont_velR.pow 2).add (continuous_const.mul (M.cont_rem.pow 2)))
  have h₁ := (M.weight_joint hk).integral_prod_right.const_mul M.m₄
  have h₂ : ∀ᵐ x ∂volume, phi x*(M.velR x ^ 2+k*M.rem x ^ 2) ≤
      M.m₄ * (∫ t, weight k (t,x) ∂M.μ) :=
    (M.weight_joint hk).prod_left_ae.mono fun x hx => M.weight_cs hk x hx
  have hi := h₁.mono_nonneg hc.aestronglyMeasurable
    (.of_forall fun x => by have := phi_pos x; positivity) h₂
  apply bound_integral hc hi
  apply (integral_mono_ae hi h₁ h₂).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (M.weight_total hk) M.p4).trans
  have hq : M.m₄^2 ≤ (0.071*M.ν)^2 := pow_le_pow_left₀ M.p4 M.fourth _
  unfold omega
  linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ tailK k*0.38^2 by unfold tailK; positivity)]

#print axioms square_bound
end Law
end AppendixE.Fit
