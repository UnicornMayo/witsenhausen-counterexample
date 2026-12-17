import ESeriesHeatSum

/-! The translated and rescaled Gaussian, with the entire generating
function evaluated on the imaginary frequency axis. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

open Complex (I)
variable {a b A₀ B₀ r : ℝ} {n k : ℕ}

theorem wave_factor (hr : 0 < r) (hb : b=r^2-1) (k : ℕ) (a x t : ℝ) :
    A a b (pole t)*freq k x t = freq k ((x-a)/r) (r*t)/(r:ℂ)^k := by
  have h₁ : pole (r*t) = (r:ℂ)*pole t := by unfold pole; push_cast;ring
  have h₂ : (pole t)^2 = -(t:ℂ)^2 := by
    rw [pole,mul_pow,neg_sq,Complex.I_sq];ring
  have h₃ : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : A a b (pole t) * (phi t:ℂ)*Complex.exp (-pole t*x) =
      (phi (r*t):ℂ)*Complex.exp (-pole (r*t)*↑((x-a)/r)) := by
    unfold A phi
    rw [Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_exp,
      ←mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,←Complex.exp_add,←Complex.exp_add,
      ←Complex.exp_add,h₁,h₂,hb]
    push_cast
    congr 2
    field_simp
    ring
  rw [freq,freq,h₁,mul_pow,Complex.ofReal_mul,Complex.ofReal_mul]
  rw [h₁] at he
  rw [eq_div_iff (pow_ne_zero k h₃)]
  linear_combination (↑(phi 0)*pole t^k*(r:ℂ)^k)*he

theorem wave_sum (hr : 0 < r) (hb : b=r^2-1) (k : ℕ) (a x t : ℝ) :
    HasSum (fun i => (P a b i:ℂ)*freq (i+k) x t)
      (freq k ((x-a)/r) (r*t)/(r:ℂ)^k) := by
  rw [←wave_factor hr hb]
  apply ((generating a b (pole t)).mul_right (freq k x t)).congr_fun
  intro i
  unfold freq
  rw [pow_add]
  ring

theorem Small.component (h : Small a b A₀ B₀ n k)
    (hr : 0 < r) (hb : b=r^2-1) (x : ℝ) :
    HasSum (fun i => P a b i * ψ (i+k) x) (ψ k ((x-a)/r)/r^(k+1)) := by
  let F (i : ℕ) (t : ℝ) := (P a b i:ℂ)*freq (i+k) x t
  have hf (i : ℕ) : Integrable (F i) volume := (freq_int (i+k) x).const_mul _
  have he (i : ℕ) : (∫ t, ‖F i t‖) = phi 0 * cost a b k i := by
    simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,freq_norm,integral_const_mul]
    unfold cost μ
    ring
  have hs : Summable fun i => ∫ t, ‖F i t‖ := by
    simp_rw [he]
    exact h.sum.1.mul_left _
  have ht := hasSum_integral_of_summable_integral_norm hf hs
  have ht' (t : ℝ) : (∑' i, F i t) = freq k ((x-a)/r) (r*t)/(r:ℂ)^k :=
    (wave_sum hr hb k a x t).tsum_eq
  simp_rw [ht'] at ht
  rw [integral_div,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hr),
    integral_freq,Complex.real_smul] at ht
  apply Complex.hasSum_ofReal.mp
  have h₀ : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [F,integral_const_mul,integral_freq] at ht
  simp only [Complex.ofReal_mul]
  convert ht using 1 <;> try rfl
  push_cast
  rw [pow_succ]
  field_simp

#print axioms Small.component
end AppendixE.Series.Thermal
