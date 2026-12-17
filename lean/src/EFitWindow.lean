import ESeries
import EFitFlux

/-! Signed state moments at the normalization used in comparison().
All endpoints are physical coordinates. The interval orientation and
the affine slope are unrestricted. -/
noncomputable section
namespace AppendixE.Fit.Compare
open Real MeasureTheory Set AppendixD.Force End.Ref
set_option maxHeartbeats 2800000
set_option maxRecDepth 8700

abbrev Moments := ℕ → ℝ
def ratio (x y : ℝ) := exp ((y-x)*(y+x)/50)
def window (z p q : ℝ) : Moments := Series.moments z p (q-p)
def full (z : ℝ) := window z (left z) (right z)

theorem ratio_eq (x y : ℝ) : ratio x y = γ x/γ y := by
  rw [eq_div_iff (gamma_pos y).ne',gamma_ratio y x,ratio,mul_comm]
  congr 2;ring

theorem window_eq (z p q : ℝ) (i : ℕ) :
    window z p q i = (∫ x in p..q, (x-z)^i*γ x)/γ z := by
  rw [window,Series.moments,add_sub_cancel]

theorem shifted (z p q h k : ℝ) (i : ℕ) :
    Series.shift (window z p q) h k i =
      (∫ x in p..q, (k*((x-z)-h))^i*γ x)/γ z := by
  rw [window,Series.shifted,add_sub_cancel]

theorem window_zero (z p q : ℝ) :
    window z p q 0 = (G q-G p)/γ z := by
  rw [window_eq,G_all]
  simp

theorem state_eq (z p q : ℝ) (i : ℕ) :
    window z (z+p) (z+q) i = Series.moments z z q i-Series.moments z z p i := by
  have := gammaCont
  have hc : Continuous (fun x => (x-z)^i*γ x) := by fun_prop
  rw [window_eq,Series.moments,Series.moments,
    ←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable z (z+p))
      (hc.intervalIntegrable _ (z+q))]
  ring

theorem full_eq (z : ℝ) (i : ℕ) :
    full z i = (∫ x, (x-z)^i ∂group z)/γ z := by
  rw [full,window_eq,group,gamma_int measurableSet_Ioc,
    intervalIntegral.integral_of_le (ordered z).le]

theorem full_mass (z : ℝ) : full z 0 = M z/γ z := by
  rw [full_eq];simp [M]

theorem full_mean (z : ℝ) : full z 1/full z 0 = b z-z := by
  have hi : Integrable (fun x => x) (group z) := int_group z continuous_id'
  have hm := m_pos z
  have hg := gamma_pos z
  rw [full_eq,full_mass]
  simp only [pow_one]
  rw [integral_sub hi (integrable_const z),integral_const,smul_eq_mul,b]
  change ((∫ x, x ∂group z)-M z*z)/γ z/(M z/γ z) = _
  unfold γ;field_simp

theorem full_first (z : ℝ) : full z 1 = (b z-z)*full z 0 := by
  rw [←full_mean,div_mul_cancel₀ _ (show full z 0 ≠ 0 by
    rw [full_mass];exact (div_pos (m_pos _) (gamma_pos _)).ne')]

theorem full_var (z : ℝ) :
    full z 2-full z 1*(b z-z) = (∫ x, (x-b z)^2 ∂group z)/γ z := by
  have hi : Integrable (fun x => (x-z)^2) (group z) := int_group z (by fun_prop)
  have hj : Integrable (fun x => x-z) (group z) := int_group z (by fun_prop)
  have hk : Integrable (fun x => (x-z)^2-2*(b z-z)*(x-z)) (group z) :=
    hi.sub (hj.const_mul _)
  have he (x : ℝ) : (x-b z)^2=(x-z)^2-2*(b z-z)*(x-z)+(b z-z)^2 := by ring
  simp_rw [he]
  rw [integral_add hk (integrable_const _),integral_sub hi (hj.const_mul _),
    integral_const_mul,integral_const,smul_eq_mul]
  have h₁ := full_first z
  rw [full_eq,full_mass] at h₁
  simp only [pow_one] at h₁
  rw [full_eq,full_eq]
  simp only [pow_one]
  unfold M at h₁
  linear_combination (b z-z)*h₁

theorem full_u (z : ℝ) : (full z 2/full z 0 - (b z-z)^2)*k z^2=u z := by
  have hm := m_pos z
  have hg := gamma_pos z
  have hv := full_var z
  rw [full_first] at hv
  have hi : 0 < full z 0 := by rw [full_mass];exact div_pos hm hg
  rw [show full z 2/full z 0-(b z-z)^2=(full z 2-(b z-z)*full z 0*(b z-z))/full z 0
    by field_simp,hv,full_mass,u,P]
  simp_rw [v,mul_pow,integral_const_mul]
  unfold γ;field_simp

theorem normalized_log {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (z y : ℝ) :
    log (m/γ z) - log (n/γ y)+(y^2-z^2)/50 = log (m/n) := by
  rw [log_div hm.ne' (gamma_pos _).ne',log_div hn.ne' (gamma_pos _).ne',
    log_div hm.ne' hn.ne',show gamma z=γ y*exp ((y^2-z^2)/50) from gamma_ratio y z,log_mul (gamma_pos _).ne' (exp_pos _).ne',log_exp]
  ring

def odds (z y : ℝ) := log (full z 0)-log (full y 0)+(y^2-z^2)/50

theorem odds_eq (z : ℝ) : odds z (N z) = L z := by
  rw [odds,full_mass,full_mass,normalized_log (m_pos _) (m_pos _),L]

theorem odds_mirror (z : ℝ) : -odds (-N (-z)) z = L (-z) := by
  rw [odds,full_mass,full_mass,normalized_log (m_pos _) (m_pos _),L,even_mass,
    even_mass z,←log_inv,inv_div]

#print axioms full_u
#print axioms normalized_log
end AppendixE.Fit.Compare
