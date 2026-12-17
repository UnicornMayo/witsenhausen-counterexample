import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Sharp rank-one domination after Lemma E.8. -/
noncomputable section
namespace WitsExt.Spectral
open InnerProductSpace Module
open scoped RealInnerProductSpace
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def op (h t : E) : Module.End ℝ E :=
  (innerₗ E t).smulRight h + (innerₗ E h).smulRight t

theorem op_apply (h t x : E) : op h t x = ⟪t,x⟫ • h + ⟪h,x⟫ • t := rfl

def peak (h t : E) : ℝ := ⟪h,t⟫ + ‖h‖ * ‖t‖
def w (h t : E) (ξ : ℝ) : E := ξ • h + (2 * ξ)⁻¹ • t

theorem quadratic (h t x : E) : ⟪op h t x,x⟫ = 2 * ⟪h,x⟫ * ⟪t,x⟫ := by
  rw [op_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  ring

theorem dominates (h t x : E) {ξ : ℝ} (hξ : 0 < ξ) :
    ⟪op h t x,x⟫ ≤ ⟪w h t ξ,x⟫ ^ 2 := by
  rw [quadratic,w,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have eq : 2 * ⟪h,x⟫ * ⟪t,x⟫ =
      4 * (ξ * ⟪h,x⟫) * ((2 * ξ)⁻¹ * ⟪t,x⟫) := by field_simp; ring
  rw [eq]
  linarith only [sq_nonneg (ξ * ⟪h,x⟫ - (2 * ξ)⁻¹ * ⟪t,x⟫)]

theorem norm_identity (h t : E) {ξ : ℝ} (hξ : 0 < ξ) :
    ‖w h t ξ‖ ^ 2 = peak h t + (ξ * ‖h‖ - ‖t‖ / (2*ξ)) ^ 2 := by
  rw [w,norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,
    real_inner_smul_right,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hξ,abs_of_pos (by positivity),peak]
  field_simp
  ring

/-- Two zero cases can give a limiting infimum instead of a minimizing scale. -/
theorem scale_exists (h t : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ ‖w h t ξ‖ ^ 2 ≤ peak h t + ε := by
  by_cases hz : h = 0
  · by_cases tz : t = 0
    · exact ⟨1,one_pos,by simp [hz,tz,w,peak,hε.le]⟩
    have tp := norm_pos_iff.mpr tz
    have ep := Real.sqrt_pos.mpr hε
    let ξ := ‖t‖ / (2 * Real.sqrt ε)
    have xp : 0 < ξ := by unfold ξ; positivity
    have eq : ‖t‖ / (2*ξ) = Real.sqrt ε := by unfold ξ; field_simp
    refine ⟨ξ,xp,?_⟩
    rw [norm_identity h t xp,eq,hz,norm_zero,mul_zero,zero_sub,neg_sq,Real.sq_sqrt hε.le]
  have hp := norm_pos_iff.mpr hz
  by_cases tz : t = 0
  · have ep := Real.sqrt_pos.mpr hε
    let ξ := Real.sqrt ε / ‖h‖
    have xp : 0 < ξ := by unfold ξ; positivity
    refine ⟨ξ,xp,?_⟩
    rw [norm_identity h t xp,tz,norm_zero,zero_div,sub_zero,
      show ξ * ‖h‖ = Real.sqrt ε by unfold ξ; field_simp,Real.sq_sqrt hε.le]
  have tp := norm_pos_iff.mpr tz
  let ξ := Real.sqrt (‖t‖ / (2 * ‖h‖))
  have xp : 0 < ξ := by unfold ξ; positivity
  have eq : ξ * ‖h‖ = ‖t‖ / (2*ξ) := by
    have e : ξ ^ 2 = ‖t‖ / (2 * ‖h‖) := Real.sq_sqrt (by positivity)
    apply (eq_div_iff (by positivity : 2*ξ ≠ 0)).mpr
    linarith only [(eq_div_iff (by positivity : 2 * ‖h‖ ≠ 0)).mp e]
  refine ⟨ξ,xp,?_⟩
  rw [norm_identity h t xp,eq,sub_self]
  simpa using hε.le

def majorants (h t : E) : Set ℝ := {r | ∃ ξ : ℝ, 0 < ξ ∧ r = ‖w h t ξ‖ ^ 2}

theorem scale_glb (h t : E) : IsGLB (majorants h t) (peak h t) := by
  constructor
  · rintro r ⟨ξ,hξ,rfl⟩
    rw [norm_identity h t hξ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  intro b hb
  by_contra! e
  obtain ⟨ξ,hξ,hb'⟩ := scale_exists h t (show 0 < (b - peak h t)/2 by linarith)
  have low : b ≤ ‖w h t ξ‖ ^ 2 := hb ⟨ξ,hξ,rfl⟩
  linarith

theorem scale_inf (h t : E) : sInf (majorants h t) = peak h t :=
  (scale_glb h t).csInf_eq ⟨_,1,one_pos,rfl⟩

theorem rayleigh_le (h t x : E) (hx : x ≠ 0) :
    ⟪op h t x,x⟫ / ‖x‖ ^ 2 ≤ peak h t := by
  apply (scale_glb h t).2
  rintro r ⟨ξ,hξ,rfl⟩
  apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mpr
  apply (dominates h t x hξ).trans
  rw [← mul_pow,← sq_abs ⟪w h t ξ,x⟫]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

theorem upper (h t x : E) :
    2 * ⟪h,x⟫ * ⟪t,x⟫ ≤ (⟪h,t⟫ + ‖h‖ * ‖t‖) * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← quadratic]
  exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp (rayleigh_le h t x hx)

theorem bisector (h t : E) :
    op h t (‖t‖ • h + ‖h‖ • t) = peak h t • (‖t‖ • h + ‖h‖ • t) := by
  simp only [op_apply,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,show ⟪t,h⟫ = ⟪h,t⟫ from real_inner_comm _ _,peak]
  module

section
variable [FiniteDimensional ℝ E]

private theorem perp (dim : 2 ≤ finrank ℝ E) (h : E) (hz : h ≠ 0) :
    ∃ x : E, x ≠ 0 ∧ ⟪h,x⟫ = 0 := by
  let S := Submodule.span ℝ ({h} : Set E)
  have fd := S.finrank_add_finrank_orthogonal
  have fs : finrank ℝ S = 1 := finrank_span_singleton hz
  have hp : 0 < finrank ℝ Sᗮ := by omega
  obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp hp
  exact ⟨x,fun e => hx (Subtype.ext e),
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property⟩

/-- When the bisector vanishes, a direction orthogonal to h gives the maximum
zero. If h itself vanishes we may use any nonzero vector. -/
theorem eigenvector (dim : 2 ≤ finrank ℝ E) (h t : E) :
    ∃ x : E, x ≠ 0 ∧ op h t x = peak h t • x := by
  by_cases hz : h = 0
  · obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp (show 0 < finrank ℝ E by omega)
    exact ⟨x,hx,by simp [hz,op_apply,peak]⟩
  by_cases hb : ‖t‖ • h + ‖h‖ • t = 0
  · obtain ⟨x,hx,hhx⟩ := perp dim h hz
    have hn := (norm_pos_iff.mpr hz).ne'
    have ht : ⟪t,x⟫ = 0 := by
      have a := congrArg (fun y : E => ⟪y,x⟫) hb
      simp only [inner_add_left,real_inner_smul_left,hhx,mul_zero,zero_add,inner_zero_left] at a
      exact (mul_eq_zero.mp a).resolve_left hn
    have he : peak h t = 0 := by
      have a := congrArg (fun y : E => ⟪h,y⟫) hb
      simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,inner_zero_right] at a
      apply (mul_eq_zero.mp (show ‖h‖ * peak h t = 0 by unfold peak; linarith only [a])).resolve_left hn
    exact ⟨x,hx,by simp [op_apply,he,ht,hhx]⟩
  exact ⟨_,hb,bisector h t⟩

theorem unit_eigenvector (dim : 2 ≤ finrank ℝ E) (h t : E) :
    ∃ x : E, ‖x‖ = 1 ∧ op h t x = peak h t • x := by
  obtain ⟨x,hx,he⟩ := eigenvector dim h t
  refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx, ?_⟩
  rw [map_smul,he,smul_comm]

theorem attained (dim : 2 ≤ finrank ℝ E) (h t : E) :
    ∃ x : E, ‖x‖ = 1 ∧ 2 * ⟪h,x⟫ * ⟪t,x⟫ = ⟪h,t⟫ + ‖h‖ * ‖t‖ := by
  obtain ⟨x,hx,he⟩ := unit_eigenvector dim h t
  refine ⟨x,hx,?_⟩
  rw [← quadratic,he,real_inner_smul_left,real_inner_self_eq_norm_sq,hx,one_pow,mul_one,peak]

theorem rayleigh_max (dim : 2 ≤ finrank ℝ E) (h t : E) :
    IsGreatest {r : ℝ | ∃ x : E, x ≠ 0 ∧ r = ⟪op h t x,x⟫ / ‖x‖ ^ 2} (peak h t) := by
  constructor
  · obtain ⟨x,hx,he⟩ := unit_eigenvector dim h t
    refine ⟨x,norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero),?_⟩
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hx,one_pow,mul_one,div_one]
  rintro _ ⟨x,hx,rfl⟩
  exact rayleigh_le h t x hx

theorem largest_eigenvalue (dim : 2 ≤ finrank ℝ E) (h t : E) :
    IsGreatest {r : ℝ | (op h t).HasEigenvalue r} (peak h t) := by
  constructor
  · obtain ⟨x,hx,he⟩ := eigenvector dim h t
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_eigenspace_iff.mpr he,hx⟩
  intro r hr
  obtain ⟨x,hx⟩ := Module.End.HasEigenvalue.exists_hasEigenvector
    (show (op h t).HasEigenvalue r from hr)
  have hu := rayleigh_le h t x hx.2
  rw [Module.End.HasEigenvector.apply_eq_smul hx,real_inner_smul_left,real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ _ (pow_pos (norm_pos_iff.mpr hx.2) 2).ne'] at hu
  exact hu

/-- The sharp majorant over all positive scales is exactly the top eigenvalue. -/
theorem sharp (dim : 2 ≤ finrank ℝ E) (h t : E) :
    sInf (majorants h t) = ⟪h,t⟫ + ‖h‖ * ‖t‖ ∧
    IsGreatest {r : ℝ | (op h t).HasEigenvalue r} (sInf (majorants h t)) := by
  rw [scale_inf]
  exact ⟨rfl,largest_eigenvalue dim h t⟩

end
#print axioms dominates
#print axioms upper
#print axioms scale_inf
#print axioms attained
#print axioms rayleigh_max
#print axioms sharp
end WitsExt.Spectral
