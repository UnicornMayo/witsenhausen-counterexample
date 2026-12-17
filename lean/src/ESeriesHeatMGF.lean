import ESeriesHeatBeta

/-! Differentiating the moment generating function under the integral
and extracting the coefficients by the Leibniz formula. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

open Space

def integrand (n : ℕ) (u t : ℝ) := t^n*K t*exp (u*t)
def M (n : ℕ) (u : ℝ) := ∫ t, integrand n u t
def strip := Ioo (-(1/4:ℝ)) (1/4)
theorem open_strip : IsOpen strip := isOpen_Ioo
theorem zero_strip : (0:ℝ) ∈ strip := by norm_num [strip]
theorem integrand_cont (n : ℕ) (u : ℝ) : Continuous (integrand n u) :=
  ((continuous_id'.pow n).mul K_cont).mul ((continuous_id'.const_mul u).rexp)

theorem K_dom (n : ℕ) {u : ℝ} (hu : u ∈ strip) (t : ℝ) :
    ‖integrand n u t‖ ≤ |t|^n*lap (1/4) t := by
  have ht := mul_le_mul_of_nonneg_right
    (abs_le.mpr ⟨hu.1.le,hu.2.le⟩ : |u| ≤ 1/4) (abs_nonneg t)
  have hv := (le_abs_self (u*t)).trans ((abs_mul u t).le.trans ht)
  rw [Real.norm_eq_abs,integrand,abs_mul,abs_mul,abs_pow,
    abs_of_pos (exp_pos _),abs_of_pos (K_pos _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (lap_bound t) (exp_pos _).le)
  rw [lap,←exp_add,lap,exp_le_exp]
  linarith only [hv]

theorem K_deriv (n : ℕ) {u : ℝ} (hu : u ∈ strip) :
    HasDerivAt (M n) (M (n+1) u) u := by
  have hi : Integrable (integrand n u) volume :=
    Integrable.mono' (absInt (by norm_num : (0:ℝ)<1/4) _)
      (integrand_cont _ _).aestronglyMeasurable (.of_forall (K_dom n hu))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=integrand n) (F':=integrand (n+1)) (open_strip.mem_nhds hu)
    (.of_forall fun v => (integrand_cont n v).aestronglyMeasurable)
    hi (integrand_cont _ _).aestronglyMeasurable
    (.of_forall fun t v hv => K_dom (n+1) hv t)
    (absInt (by norm_num : (0:ℝ)<1/4) _) ?_).2
  refine .of_forall fun t v _ => ?_
  refine ((((hasDerivAt_id' v).mul_const t).exp).const_mul (t^n*K t)).congr_deriv ?_
  rw [integrand,pow_succ]
  ring

theorem K_iter (n : ℕ) : iteratedDeriv n (M 0) =ᶠ[𝓝 (0:ℝ)] M n := by
  induction n with
  | zero => rw [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine ih.deriv.trans ?_
    filter_upwards [open_strip.mem_nhds zero_strip] with t ht
    exact (K_deriv n ht).deriv

theorem K_local : M 0 =ᶠ[𝓝 (0:ℝ)] fun t => π/cos (π*t) := by
  filter_upwards [open_strip.mem_nhds zero_strip] with t ht
  simpa only [M,integrand,pow_zero,one_mul] using K_mgf
    (u:=t) (by linarith only [ht.1]) (by linarith only [ht.2])

def C (t : ℝ) := cos (π*t)

theorem relation (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range (n+1), n.choose i * iteratedDeriv i C 0 * M (n-i) 0) = 0 := by
  have hh : C * M 0 =ᶠ[𝓝 (0:ℝ)] fun _ => π := by
    have hv : ∀ᶠ t in 𝓝 (0:ℝ), cos (π*t) ≠ 0 :=
      (show Continuous C by unfold C;fun_prop).continuousAt.eventually_ne (by simp [C])
    filter_upwards [hv,K_local] with t ht he
    rw [Pi.mul_apply,C,he,mul_div_cancel₀ _ ht]
  have hm : ContDiffAt ℝ n (M 0) 0 :=
    ContDiffAt.congr_of_eventuallyEq (by fun_prop (disch := simp)) K_local
  have hc : ContDiffAt ℝ n C 0 := by unfold C;fun_prop
  have he := hh.iteratedDeriv_eq n
  rw [iteratedDeriv_mul hc hm] at he
  simp only [iteratedDeriv_const,ite_eq_right hn.ne'] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i _
  rw [(K_iter (n-i)).eq_of_nhds]

#print axioms relation
end AppendixE.Series.Thermal
