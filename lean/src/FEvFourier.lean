import FEvShift

/-! Appendix F.2. Fourier inversion with the explicit 1/(2π) normalization.
The integrability proof uses the Gaussian at the target variance. -/
noncomputable section
namespace AppendixF.Even
open Real MeasureTheory Function AppendixA AppendixE AppendixE.Series
open AppendixE.Series.Thermal
open Complex (I)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def kernel (D ℓ a b : ℝ) (k : ℕ) (t ξ : ℝ) : ℂ :=
  Space.K t * (Thermal.A a b (pole ξ) * freq k ((t+ℓ)/D) ξ)

theorem kernel_eq (D ℓ a b : ℝ) (k : ℕ) (t ξ : ℝ) :
    kernel D ℓ a b k t ξ =
    (1/(2*(π:ℂ))) * (Space.K t * Complex.exp (I*ξ*(t+ℓ)/D-(ξ:ℂ)^2/2) *
      (-I*ξ)^k * Complex.exp (-I*a*ξ-b*(ξ:ℂ)^2/2)) := by
  have h : (phi 0 * phi ξ : ℝ) = (1/(2*π))*exp (-ξ^2/2) := by
    rw [phi,phi,div_mul_div_comm,←sq,sq_sqrt (by positivity)]
    norm_num
    ring
  have hp : (pole ξ)^2 = -(ξ:ℂ)^2 := by
    rw [pole,mul_pow,neg_sq,Complex.I_sq];ring
  unfold kernel Thermal.A freq
  rw [h,hp,Complex.ofReal_mul,Complex.ofReal_exp]
  rw [show (I*ξ*(t+ℓ)/D-(ξ:ℂ)^2/2)= -(ξ:ℂ)^2/2 + (-pole ξ*↑((t+ℓ)/D))
    by unfold pole;push_cast;ring,Complex.exp_add (-(ξ:ℂ)^2/2)]
  rw [show -I*a*ξ-b*(ξ:ℂ)^2/2 = a*pole ξ+b*(-(ξ:ℂ)^2)/2 by unfold pole;ring]
  unfold pole
  push_cast
  ring

theorem kernel_scaled {D d : ℝ} (hD : 0 < D) (hd : 0 < d) (ℓ L : ℝ)
    (k : ℕ) (t ξ : ℝ) :
    kernel D ℓ ((ℓ-L)/D) (d^2/D^2-1) k t ξ =
    (Space.K t:ℂ)*(freq k ((t+L)/d) ((d/D)*ξ)/((d/D:ℝ):ℂ)^k) := by
  rw [kernel,wave_factor (div_pos hd hD) (by rw [div_pow]),
    show ((t+ℓ)/D-(ℓ-L)/D)/(d/D)=(t+L)/d by field_simp;ring]

theorem kernel_int {D d : ℝ} (hD : 0 < D) (hd : 0 < d) (ℓ L : ℝ) (k : ℕ) :
    Integrable (uncurry (kernel D ℓ ((ℓ-L)/D) (d^2/D^2-1) k)) (volume.prod volume) := by
  let r := d/D
  have hr : 0 < r := div_pos hd hD
  let f (ξ : ℝ) := freq k 0 (r*ξ)/(r:ℂ)^k
  have hi : Integrable f volume := ((freq_int k 0).comp_mul_left' hr.ne').div_const _
  have hm : Continuous (uncurry (kernel D ℓ ((ℓ-L)/D) (d^2/D^2-1) k)) := by
    have h := Space.K_cont
    unfold uncurry kernel Thermal.A freq pole phi
    fun_prop
  apply (Space.K1_int.mul_prod hi.norm).mono hm.aestronglyMeasurable
  filter_upwards with p
  apply le_of_eq
  unfold uncurry
  rw [kernel_scaled hD hd]
  unfold f r
  rw [norm_mul,norm_mul,norm_norm,Complex.norm_real,norm_div,norm_div,freq_norm,freq_norm]

theorem kernel_inner {D d : ℝ} (hD : 0 < D) (hd : 0 < d) (ℓ L : ℝ) (k : ℕ) (t : ℝ) :
    (∫ ξ, kernel D ℓ ((ℓ-L)/D) (d^2/D^2-1) k t ξ) =
    ↑(Space.K t * ψ k ((t+L)/d) / (d/D)^(k+1)) := by
  simp_rw [kernel_scaled hD hd]
  have hr := div_pos hd hD
  have hz : ((d/D:ℝ):ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [integral_const_mul,integral_div,Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hr),integral_freq,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_div _ ((d/D:ℝ)^(k+1)),Complex.ofReal_pow,Complex.ofReal_mul,pow_succ]
  field_simp

theorem fourier {D d : ℝ} (hD : 0 < D) (hd : 0 < d) (ℓ L : ℝ) (k : ℕ) :
    (↑(D^(k+1)*Gk d L k) : ℂ) =
    (1/(2*(π:ℂ))) * ∫ ξ : ℝ, ∫ t : ℝ,
      Space.K t * Complex.exp (I*ξ*(t+ℓ)/D-(ξ:ℂ)^2/2) * (-I*ξ)^k *
      Complex.exp (-I*((ℓ-L)/D:ℝ)*ξ-((d^2/D^2-1:ℝ):ℂ)*(ξ:ℂ)^2/2) := by
  rw [←integral_const_mul]
  simp_rw [←integral_const_mul,←kernel_eq]
  rw [←integral_integral_swap (kernel_int hD hd ℓ L k)]
  simp_rw [kernel_inner hD hd]
  rw [integral_complex_ofReal,integral_div]
  congr 1
  change _ = center d L k/(d/D)^(k+1)
  rw [center_eq hd,Gk_eq hd,div_pow]
  field_simp

#print axioms kernel_int
#print axioms fourier
end AppendixF.Even
