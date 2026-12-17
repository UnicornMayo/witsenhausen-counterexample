import EEndMiddleSlope

/-! Polynomial bounds for the terminal comparison as the far switch
moves. Both orientations use only the nominal slope and center bounds. -/
noncomputable section
namespace AppendixE.End.Ref.Mid
open Real Set
set_option maxHeartbeats 2600000
variable {z x : ℝ}

def err (r : ℝ) := 0.036*r^2+0.48*r^3+(1.44*r^2+0.01312*r)^2
def size (z : ℝ) := 0.036*(4.2+0.14*z)

theorem polynomial {A a B U t r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.022)
    (hb : 0 ≤ B) (hb' : B ≤ 0.48) (hu : 0 ≤ U) (hu' : U ≤ 0.004)
    (ht : 0 ≤ t) (ht' : t ≤ r) (hr : 0.15 ≤ r) :
    A-err r ≤ lastP A a B U t ∧ lastP A a B U t ≤ A+0.0003 := by
  have hr' : 0 ≤ r := ht.trans ht'
  have he : polyE a U ≤ 0.036 := by
    unfold polyE
    linarith only [pow_le_pow_left₀ (add_nonneg ha hu) (add_le_add ha' hu') 2,ha',hu']
  have hp : 0 ≤ polyE a U := by unfold polyE;positivity
  have h₁ := mul_le_mul he (pow_le_pow_left₀ ht ht' 2) (sq_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hb' (pow_le_pow_left₀ ht ht' 3) (by positivity) (by norm_num)
  have h₃ : |3*B*(t^2-U)+3.28*U*t| ≤ 1.44*r^2+0.01312*r := by
    have hs : |t^2-U| ≤ r^2 := abs_le.mpr
      ⟨by linarith only [hu',pow_le_pow_left₀ (by norm_num) hr 2,sq_nonneg t],
       by linarith only [pow_le_pow_left₀ ht ht' 2,hu]⟩
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*B),
      abs_of_nonneg (by positivity : 0 ≤ 3.28*U*t)]
    exact add_le_add (mul_le_mul (by linarith) hs (abs_nonneg _) (by norm_num))
      (mul_le_mul (by linarith) ht' ht (by norm_num))
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs] at h₄
  have h₅ : 3*U*t-t^3 ≤ 2*U*√U := by
    have he : (t-√U)^2*(t+2*√U) = t^3-3*(√U)^2*t+2*(√U)^2*√U := by ring
    rw [sq_sqrt hu] at he
    linarith only [he,mul_nonneg (sq_nonneg (t-√U)) (show 0 ≤ t+2*√U by positivity)]
  have h₆ : √U ≤ 0.064 := by rw [sqrt_le_left (by norm_num)];linarith
  unfold lastP err
  exact ⟨by linarith only [h₁,h₂,h₄,mul_nonneg hb (mul_nonneg hu ht),sq_nonneg U],
    by linarith only [mul_le_mul_of_nonneg_left h₅ hb,
      mul_le_mul (mul_le_mul hb' hu' hu (by norm_num)) h₆ (sqrt_nonneg _) (by norm_num),
      pow_le_pow_left₀ hu hu' 2,mul_nonneg hp (sq_nonneg t),
      sq_nonneg (3*B*(t^2-U)+3.28*U*t)]⟩

theorem k_range (hz : |z| ≤ 26) : 0.020 ≤ k z ∧ k z ≤ 0.036 := by
  refine ⟨?_,(abs_le.mp (k_bound hz)).2⟩
  rw [k,le_div_iff₀ (by linarith [stiffness26 hz])]
  unfold stiffness
  linarith only [(nominal_upper hz).1,(nominal_upper (z:=-z) (by rwa [abs_neg])).1]

theorem band (hl : 7.30 ≤ z) (hu : z < 17) :
    0.08*z ≤ z-b z ∧ z-b z ≤ 0.14*z := by
  have hz : |z| ≤ 26 := by rw [abs_of_nonneg (by linarith)];linarith
  have hc := Shape.centered hz
  have hn := hc.near
  have hf := hc.far
  rw [min_eq_left (by linarith)] at hn
  rw [max_eq_right (by linarith)] at hf
  exact ⟨hn,hf⟩

theorem predictor (hl : 7.30 ≤ z) (hu : z < 17) (hx : z+2.16 ≤ x) :
    0 ≤ v z x ∧ v z x ≤ 0.036*(x-z+0.14*z) ∧
    0.0008*(x-z+0.08*z)^2 ≤ stiffness z*(v z x)^2 ∧
    stiffness z*(v z x)^2 ≤ 0.00144*(x-z+0.14*z)^2 := by
  have hz : |z| ≤ 26 := by rw [abs_of_nonneg (by linarith)];linarith
  obtain ⟨h₁,h₂⟩ := band hl hu
  obtain ⟨h₃,h₄⟩ := k_range hz
  have hp : 0 ≤ x-b z := by linarith
  have hk : stiffness z*k z=0.04 := mul_div_cancel₀ _ (by linarith [stiffness26 hz])
  have he : stiffness z*(v z x)^2=0.04*k z*(x-b z)^2 := by
    unfold v
    rw [mul_pow,pow_two (k z),←mul_assoc,←mul_assoc,hk]
  rw [he]
  exact ⟨mul_nonneg (by linarith) hp,mul_le_mul h₄ (by linarith) hp (by norm_num),
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      (sq_nonneg _) (by linarith),
    mul_le_mul (by linarith) (pow_le_pow_left₀ hp (by linarith) 2) (sq_nonneg _) (by norm_num)⟩

theorem Pbounds {r : ℝ} (hl : 7.30 ≤ z) (hu : z < 17) (hx : z+2.16 ≤ x)
    (ha : alpha z ≤ 0.022) (hv : u z ≤ 0.004)
    (hr : 0.15 ≤ r) (ht : 0.036*(x-z+0.14*z) ≤ r) :
    A (-z)-err r ≤ lastP (A (-z)) (alpha z) (beta (-z)) (u z) (v z x) ∧
    lastP (A (-z)) (alpha z) (beta (-z)) (u z) (v z x) ≤ A (-z)+0.0003 := by
  have hz : |z| ≤ 26 := by rw [abs_of_nonneg (by linarith)];linarith
  have hm : |-z| ≤ 26 := by rwa [abs_neg]
  have hp := predictor hl hu hx
  exact polynomial (nominal_signs hz).1 ha (nominal_signs hm).2 (nominal_upper hm).2
    (u_pos z) hv hp.1 (hp.2.1.trans ht) hr

#print axioms Pbounds
end AppendixE.End.Ref.Mid
