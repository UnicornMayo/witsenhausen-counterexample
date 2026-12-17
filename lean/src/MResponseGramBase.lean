import MStrictJump
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The two quadratic forms of simultaneous switch movements. -/
noncomputable section
namespace MainPaper.Response
open MainPaper.Strict MainPaper.Carry MeasureTheory Matrix
set_option maxHeartbeats 1700000
variable {ι : Type} {a : ℝ} {Q T : ℝ → ℝ}
  (b : Regular Q T a) (u : ι → ℝ)

def d (_b : Regular Q T a) (u : ι → ℝ) (i : ι) :=
  a * deriv Q (u i) * (T (u i) - Function.leftLim T (u i))
def W (i : ι) : Hilb (R.map T) :=
  kernel (law_ne b.signal) (Function.leftLim T (u i)) - kernel (law_ne b.signal) (T (u i))
def Γ : Matrix ι ι ℝ := Matrix.of fun i j ↦ inner ℝ (W b u i) (W b u j)

variable (hu : ∀ i, u i ∈ U) (hj : ∀ i, Function.leftLim T (u i) < T (u i))

include hu hj in
theorem d_pos (i : ι) : 0 < d b u i :=
  mul_pos (mul_pos b.pos (b.smooth _ (hu i)).2) (sub_pos.mpr (hj i))

theorem gamma_herm : (Γ b u).IsHermitian := by
  ext i j
  simp only [Γ, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, real_inner_comm]

variable [Fintype ι]

theorem gamma_apply (z : ι → ℝ) (i : ι) :
    (Γ b u *ᵥ z) i = inner ℝ (W b u i) (∑ j, z j • W b u j) := by
  simp only [Matrix.mulVec, dotProduct, Γ, Matrix.of_apply, inner_sum, real_inner_smul_right,
    mul_comm]

theorem gamma_pair (z w : ι → ℝ) :
    z ⬝ᵥ (Γ b u *ᵥ w) = inner ℝ (∑ i, z i • W b u i) (∑ j, w j • W b u j) := by
  simp only [dotProduct, gamma_apply, sum_inner, real_inner_smul_left]

theorem gamma_quad (z : ι → ℝ) :
    z ⬝ᵥ (Γ b u *ᵥ z) = ‖∑ i, z i • W b u i‖^2 := by
  rw [gamma_pair, real_inner_self_eq_norm_sq]

variable [DecidableEq ι]

def Λ : Matrix ι ι ℝ := Matrix.diagonal (d b u)
def response : Matrix ι ι ℝ := (Λ b u)⁻¹ * Γ b u
def weightedNorm (z : ι → ℝ) := Real.sqrt (z ⬝ᵥ (Λ b u *ᵥ z))

include hu hj
omit [Fintype ι] in
theorem lambda_pos : (Λ b u).PosDef := Matrix.PosDef.diagonal (d_pos b u hu hj)

theorem lambda_inv : (Λ b u)⁻¹ = Matrix.diagonal (fun i ↦ (d b u i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Λ, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (d_pos b u hu hj i).ne')

theorem response_apply (z : ι → ℝ) (i : ι) :
    (response b u *ᵥ z) i =
      inner ℝ (W b u i) (∑ j, z j • W b u j) / d b u i := by
  rw [response, lambda_inv b u hu hj, ← mulVec_mulVec, mulVec_diagonal,
    gamma_apply, div_eq_inv_mul]

#print axioms MainPaper.Response.response_apply
end MainPaper.Response
