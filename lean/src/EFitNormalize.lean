import EFitPrice
import EEndRemoval

/-! Conversion between interval, restricted and conditional integrals
for the initial state. -/
noncomputable section
namespace AppendixE.Fit
open Real MeasureTheory Set AppendixD End.Ref
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500

def mass (p q : ℝ) := G q-G p

variable {p q z : ℝ}
theorem scaled (hp : p < q) (f : ℝ → ℝ) :
    mass p q*(∫ x, f x ∂Bayes.group p q) = (∫ x in p..q, f x * γ x) := by
  have hm : mass p q = Bayes.source.real (Icc p q) := by
    rw [mass,G_increment hp.le,intervalIntegral.integral_of_le hp.le]
    have h := Force.gamma_int (s:=Icc p q) measurableSet_Icc (fun _ => (1:ℝ))
    simp only [setIntegral_const,one_mul,smul_eq_mul,mul_one,integral_Icc_eq_integral_Ioc] at h
    exact h.symm
  have hz := ENNReal.toReal_pos (Bayes.group_positive hp) (measure_ne_top _ _)
  rw [hm,measureReal_def,Bayes.integral_group,ENNReal.toReal_inv,←mul_assoc,mul_inv_cancel₀ hz.ne',
    one_mul,intervalIntegral.integral_of_le hp.le,integral_Icc_eq_integral_Ioc]
  simp_rw [Force.gamma_pdf,mul_comm (Force.gamma _)]

theorem restrict_eq (hp : p < q) (f : ℝ → ℝ) :
    (∫ x in Icc p q, f x ∂Bayes.source) = (∫ x in p..q, f x * γ x) := by
  rw [Force.gamma_int measurableSet_Icc,intervalIntegral.integral_of_le hp.le,integral_Icc_eq_integral_Ioc]

theorem mass_pos (hp : p < q) : 0 < mass p q := by
  exact sub_pos.mpr (stateLaw.strict hp)

theorem reference_mass (z : ℝ) : mass (left z) (right z) = M z := by
  rw [mass,G_increment (ordered z).le,m_integral]
  simp_rw [←Switch.pdf,Force.gamma_pdf]


theorem reference_eq (z : ℝ) (f : ℝ → ℝ) :
    M z * (∫ x, f x ∂Bayes.group (left z) (right z)) = (∫ x, f x ∂End.Ref.group z) := by
  rw [←reference_mass,scaled (ordered z),intervalIntegral.integral_of_le (ordered z).le,
    End.Ref.group,Force.gamma_int measurableSet_Ioc]

theorem reference_mean (z : ℝ) : (∫ x, x ∂Bayes.group (left z) (right z)) = b z := by
  rw [b,eq_div_iff (m_pos _).ne',mul_comm]
  exact reference_eq z id

theorem reference_square (z : ℝ) :
    u z = (k z)^2 * Bayes.stateVar (left z) (right z) := by
  have hh := reference_eq z (fun x => v z x^2)
  change M z * (∫ x, v z x^2 ∂Bayes.group (left z) (right z)) = End.Ref.P z at hh
  rw [u,←hh,mul_div_cancel_left₀ _ (m_pos _).ne',Bayes.stateVar,reference_mean]
  unfold v
  simp_rw [mul_pow,integral_const_mul]

theorem width_768 (hz : |z| ≤ 26) : width z ≤ 7.68 := by
  have h₁ : End.Ref.R 26 ≤ 4.0865 := by
    unfold End.Ref.R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  have h₂ : End.Ref.R (-26) ≤ 3.5935 := by
    unfold End.Ref.R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  exact (width_mono hz).trans (by unfold width; linarith)

theorem ref_var (hz : |z| ≤ 26) : Bayes.stateVar (left z) (right z) ≤ 4.56 := by
  apply (Bayes.state_bound (ordered z)).trans
  rw [div_le_iff₀ (by positivity)]
  have hw : right z-left z ≤ 7.68 := (length z).le.trans (width_768 hz)
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr (ordered z).le) hw 2]

theorem ref_small (hz : |z| ≤ 26) (hk : |k z| ≤ 0.036) : u z ≤ 0.00591 := by
  rw [reference_square]
  have hv := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at hv
  have hw := mul_le_mul_of_nonneg_left (ref_var hz) (sq_nonneg (k z))
  linarith only [hv,hw]

theorem nominal_valid (hz : |z| ≤ 26) (h : Price.nominalPredictor.ReferenceBounds)
    (l r : Slot) : (nominalSite z l r).Valid := by
  obtain ⟨hb,hk⟩ := h z hz
  have hn : |k z| ≤ 0.036 := hk
  refine ⟨?_,?_,hb.size,u_pos z,ref_small hz hn⟩
  · rw [nominal_den];linarith only [stiffness_lower hz]
  rw [Site.k,nominal_den]; exact hn

#print axioms nominal_valid
end AppendixE.Fit
