import FSigned

/-! The kernel of the first-order change consists exactly of the
multiples of the initial action measure. -/
noncomputable section
namespace AppendixF.Mix
open MeasureTheory AppendixA AppendixD.Bayes Set
set_option maxHeartbeats 2000000

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem p_deriv_all (α : Measure ℝ) [IsFiniteMeasure α] (y : ℝ) :
    HasDerivAt (p α) (q α y - y*p α y) y := by
  by_cases ha : α = 0
  · subst α
    simp only [p,den,q,integral_zero_measure,mul_zero,sub_zero]
    rw [show p 0 = fun _ => 0 by funext t; simp [p,den]]
    exact hasDerivAt_const y (0:ℝ)
  apply (p_deriv ha y).congr_deriv
  rw [sub_mul,g_mul ha]

theorem kernel_integral (α : Measure ℝ) [IsFiniteMeasure α] (a y : ℝ) :
    (∫ s, (s-a)*phi (y-s) ∂α) = q α y - a*p α y := by
  have he : (fun s => (s-a)*phi (y-s)) =
      (fun s => phi (y-s)*s) - (fun s => a*lk id y s) := by
    funext s
    simp only [Pi.sub_apply,lk,id_eq]
    ring
  rw [he,integral_sub' (q_int α y) ((lk_int measurable_id y).const_mul a),integral_const_mul]
  rfl

theorem relative_deriv (hm : μ ≠ 0) (σ : SignedMeasure ℝ) (y : ℝ) :
    HasDerivAt (relative μ σ) (signedU μ σ y / p μ y) y := by
  have hp := (p_pos hm y).ne'
  refine (((p_deriv_all σ.toJordanDecomposition.posPart y).sub
    (p_deriv_all σ.toJordanDecomposition.negPart y)).div (p_deriv hm y) hp).congr_deriv ?_
  rw [signedU,kernel_integral,kernel_integral,Pi.sub_apply]
  field_simp
  ring

theorem signed_identity (hm : μ ≠ 0) (σ : SignedMeasure ℝ) (y : ℝ) :
    signedU μ σ y = p μ y * deriv (relative μ σ) y := by
  rw [(relative_deriv hm σ y).deriv,mul_div_cancel₀ _ (p_pos hm y).ne']

theorem relative_eq (hm : μ ≠ 0) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    relative μ (ν.toSignedMeasure - μ.toSignedMeasure) = u μ ν := by
  funext y
  rw [relative,signedP_difference,sub_div,div_self (p_pos hm y).ne']
  rfl

theorem difference_identity (hm : μ ≠ 0) (ν : Measure ℝ) [IsFiniteMeasure ν] (y : ℝ) :
    signedU μ (ν.toSignedMeasure - μ.toSignedMeasure) y = p μ y * deriv (u μ ν) y := by
  rw [signed_identity hm,relative_eq hm]

theorem kernel_iff (hm : μ ≠ 0) (σ : SignedMeasure ℝ) :
    signedU μ σ = 0 ↔ ∃ c : ℝ, σ = c • μ.toSignedMeasure := by
  constructor
  · intro he
    have hd : Differentiable ℝ (relative μ σ) := fun y => (relative_deriv hm σ y).differentiableAt
    have hz (y : ℝ) : deriv (relative μ σ) y = 0 := by
      rw [(relative_deriv hm σ y).deriv,he,Pi.zero_apply,zero_div]
    refine ⟨relative μ σ 0,(signedP_multiple σ _).mp ?_⟩
    intro y
    exact (div_eq_iff (p_pos hm y).ne').mp (is_const_of_deriv_eq_zero hd hz y 0)
  rintro ⟨c,hc⟩
  have he : relative μ σ = fun _ => c := by
    funext y
    rw [relative,(signedP_multiple σ _).mpr hc y,mul_div_cancel_right₀ _ (p_pos hm y).ne']
  funext y
  rw [signed_identity hm,he,deriv_const,mul_zero,Pi.zero_apply]

#print axioms difference_identity
#print axioms kernel_iff
end AppendixF.Mix
