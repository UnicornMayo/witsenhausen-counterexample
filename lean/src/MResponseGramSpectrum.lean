import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Spectrum of a positive quadratic form strictly bounded by a
positive diagonal form. The conclusion concerns the complex spectrum
of the real response matrix and includes reality of all eigenvalues. -/
noncomputable section
namespace MainPaper.Response
open Matrix
set_option maxHeartbeats 1800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem eigen_lt {B : Matrix ι ι ℝ} (hp : B.PosDef) (hl : (1-B).PosDef)
    (i : ι) : hp.1.eigenvalues i < 1 := by
  let v : ι → ℝ := (hp.1.eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := by
    intro h
    apply hp.1.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun h j
  have he : B *ᵥ v = hp.1.eigenvalues i • v := hp.1.mulVec_eigenvectorBasis i
  have h := hl.dotProduct_mulVec_pos hv
  rw [sub_mulVec,one_mulVec,he,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    ← one_sub_mul] at h
  have hk := (Matrix.PosDef.one (n := ι) (R := ℝ)).dotProduct_mulVec_pos hv
  rw [one_mulVec] at hk
  exact sub_pos.mp (pos_of_mul_pos_left h hk.le)

theorem response_spectrum {d : ι → ℝ} {G : Matrix ι ι ℝ} (hd : ∀ i, 0 < d i)
    (hg : G.PosDef) (hb : (diagonal d - G).PosDef) :
    ∀ z ∈ spectrum ℂ (((diagonal d)⁻¹ * G).map Complex.ofReal),
      z.im = 0 ∧ 0 < z.re ∧ z.re < 1 := by
  let v := fun i ↦ Real.sqrt (d i)⁻¹
  let L := diagonal v
  have hv (i : ι) : 0 < v i := Real.sqrt_pos.mpr (inv_pos.mpr (hd i))
  have he (i : ι) : v i * v i = (d i)⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr (hd i).le)
  have hi : Function.Injective L.mulVec := by
    intro x y h
    ext i
    have h' := congrFun h i
    simp only [L, mulVec_diagonal] at h'
    exact mul_left_cancel₀ (hv i).ne' h'
  have ht : Lᴴ = L := isHermitian_diagonal v
  have hinv : (diagonal d)⁻¹ = L * L := by
    apply Matrix.inv_eq_right_inv
    rw [show L = diagonal v from rfl, diagonal_mul_diagonal, diagonal_mul_diagonal,
      ← diagonal_one]
    apply congrArg diagonal
    funext i
    rw [he, mul_inv_cancel₀ (hd i).ne']
  have hunit : L * diagonal d * L = 1 := by
    rw [show L = diagonal v from rfl, diagonal_mul_diagonal, diagonal_mul_diagonal,
      ← diagonal_one]
    apply congrArg diagonal
    funext i
    rw [mul_right_comm, he, inv_mul_cancel₀ (hd i).ne']
  have hp := hg.conjTranspose_mul_mul_same hi
  have hl := hb.conjTranspose_mul_mul_same hi
  rw [ht] at hp
  rw [ht, mul_sub, sub_mul, hunit] at hl
  have hc : ((diagonal d)⁻¹ * G).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (hp.1.eigenvalues i)) := by
    rw [hinv, mul_assoc, Matrix.charpoly_mul_comm]
    exact hp.1.charpoly_eq
  intro z hz
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, show Complex.ofReal = ⇑Complex.ofRealHom from rfl,
    Matrix.charpoly_map, hc, Polynomial.IsRoot.def] at hz
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, sub_eq_zero] at hz
  obtain ⟨i,_,rfl⟩ := hz
  exact ⟨rfl,hp.eigenvalues_pos i,eigen_lt hp hl i⟩

#print axioms MainPaper.Response.response_spectrum
end MainPaper.Response
