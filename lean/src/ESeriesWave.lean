import ESeriesHeatMom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-! The Hermite-weighted Gaussian as a complex frequency integral. -/
noncomputable section
namespace AppendixE.Series
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

open Complex (I)
def pole (t : ℝ) : ℂ := -I*t
def freq (n : ℕ) (x t : ℝ) : ℂ :=
  ↑(phi 0 * phi t) * (pole t)^n * Complex.exp (-pole t*x)

theorem psi_add (n : ℕ) (x : ℝ) :
    ψ (n+2) x = x*ψ (n+1) x-(n+1:ℝ)*ψ n x := by
  unfold ψ
  rw [H]
  ring

theorem dpsi (n : ℕ) (x : ℝ) : HasDerivAt (ψ n) (-ψ (n+1) x) x := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [show ψ 0=phi by ext; simp [ψ,H]]
    simpa [ψ,H,mul_comm] using Free.dphi x
  | one =>
    change HasDerivAt (fun y => phi y*y) _ x
    refine ((Free.dphi x).mul (hasDerivAt_id' x)).congr_deriv ?_
    simp [ψ,H]
    ring
  | more n ha hb =>
    rw [show ψ (n+2) = fun t => t*ψ (n+1) t-(n+1:ℝ)*ψ n t from funext (psi_add n)]
    refine (((hasDerivAt_id' x).mul hb).sub (ha.const_mul (n+1:ℝ))).congr_deriv ?_
    rw [psi_add (n+1)]
    push_cast
    ring

theorem freq_norm (n : ℕ) (x t : ℝ) :
    ‖freq n x t‖ = phi 0 * (phi t * |t|^n) := by
  have he : (-pole t * x).re = 0 := by simp [pole]
  rw [freq,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (phi_pos _) (phi_pos _)),norm_pow,Complex.norm_exp,he,exp_zero]
  simp [pole,mul_assoc]

theorem freq_int (n : ℕ) (x : ℝ) : Integrable (freq n x) volume := by
  apply Integrable.mono' ((mu_int n).const_mul (phi 0))
  · exact (show Continuous (freq n x) by unfold freq pole phi;fun_prop).aestronglyMeasurable
  exact .of_forall fun t => (freq_norm n x t).le

theorem dfreq (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => freq n y t) (-freq (n+1) x t) x := by
  have hh := ((hasDerivAt_id' x).ofReal_comp.const_mul (-pole t)).cexp
  refine (hh.const_mul (↑(phi 0*phi t) * (pole t)^n : ℂ)).congr_deriv ?_
  rw [freq,pow_succ]
  push_cast
  ring

theorem integral_dfreq (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∫ t, freq n y t) (-(∫ t, freq (n+1) x t)) x := by
  rw [←integral_neg]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=freq n) (F':=fun y t => -freq (n+1) y t) univ_mem
    (.of_forall fun y => (freq_int n y).aestronglyMeasurable)
    (freq_int n x) (freq_int (n+1) x).neg.aestronglyMeasurable
    (.of_forall fun t y _ => by rw [norm_neg, freq_norm])
    ((mu_int (n+1)).const_mul (phi 0)) (.of_forall fun t y _ => dfreq n y t)).2

#print axioms dpsi
#print axioms integral_dfreq
end AppendixE.Series
