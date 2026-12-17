import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! E.5. The matrix fraction inequality with the exact loss from averaging.
No commutation of the denominators or independence of the coefficients is assumed. -/
noncomputable section
open Matrix
namespace WitsExt.Variation
variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq m]

def avg (w : ι → ℝ) (A : ι → Matrix m n ℝ) := ∑ i, w i • A i

omit [Fintype m] [DecidableEq m] in
theorem avg_pos (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (Q : ι → Matrix m m ℝ) (hQ : ∀ i, (Q i).PosDef) : (avg w Q).PosDef := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! hn
    have hz : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun j _ => hn j
    linarith
  unfold avg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact ((hQ i).smul hi).add_posSemidef
    (Matrix.posSemidef_sum _ fun j _ => (hQ j).posSemidef.smul (hw j))

def solve (Q : Matrix m m ℝ) (B : Matrix m n ℝ) (v : n → ℝ) :=
  Q⁻¹ *ᵥ B *ᵥ v

def penalty (Q : Matrix m m ℝ) (B : Matrix m n ℝ) (v : n → ℝ) :=
  v ⬝ᵥ (Bᵀ * Q⁻¹ * B) *ᵥ v


lemma normal {Q : Matrix m m ℝ} (hQ : Q.PosDef) (B : Matrix m n ℝ) (v : n → ℝ) :
    Q *ᵥ solve Q B v = B *ᵥ v := by
  unfold solve
  rw [mulVec_mulVec, Q.mul_nonsing_inv (Q.isUnit_iff_isUnit_det.mp hQ.isUnit), one_mulVec]


lemma penalty_eq (Q : Matrix m m ℝ) (B : Matrix m n ℝ) (v : n → ℝ) :
    penalty Q B v = solve Q B v ⬝ᵥ B *ᵥ v := by
  unfold penalty solve
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]


lemma gap {Q : Matrix m m ℝ} (hQ : Q.PosDef) (B : Matrix m n ℝ) (v : n → ℝ)
    (u : m → ℝ) :
    (solve Q B v - u) ⬝ᵥ Q *ᵥ (solve Q B v - u) =
      penalty Q B v - 2 * (u ⬝ᵥ B *ᵥ v) + u ⬝ᵥ Q *ᵥ u := by
  have hs := dotProduct_transpose_mulVec Q (solve Q B v) u
  rw [(isHermitian_iff_isSymm.mp hQ.isHermitian).eq, normal hQ] at hs
  rw [mulVec_sub, normal hQ, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs, penalty_eq]
  ring

theorem average_identity (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (Q : ι → Matrix m m ℝ) (hQ : ∀ i, (Q i).PosDef) (B : ι → Matrix m n ℝ)
    (v : n → ℝ) :
    let u := solve (avg w Q) (avg w B) v
    ∑ i, w i * ((solve (Q i) (B i) v - u) ⬝ᵥ Q i *ᵥ (solve (Q i) (B i) v - u)) =
      (∑ i, w i * penalty (Q i) (B i) v) - penalty (avg w Q) (avg w B) v := by
  intro u
  have hb : u ⬝ᵥ (avg w B) *ᵥ v = ∑ i, w i * (u ⬝ᵥ B i *ᵥ v) := by
    simp only [avg, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have hq : u ⬝ᵥ (avg w Q) *ᵥ u = ∑ i, w i * (u ⬝ᵥ Q i *ᵥ u) := by
    simp only [avg, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  calc
    _ = ∑ i, (w i * penalty (Q i) (B i) v - 2 * (w i * (u ⬝ᵥ B i *ᵥ v)) +
          w i * (u ⬝ᵥ Q i *ᵥ u)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [gap (hQ i)]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← hb, ← hq, penalty_eq (avg w Q)]
      have hu : avg w Q *ᵥ u = avg w B *ᵥ v := normal (avg_pos w hw hw' Q hQ) _ _
      rw [hu]
      dsimp [u]
      ring

theorem average_penalty (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (Q : ι → Matrix m m ℝ) (hQ : ∀ i, (Q i).PosDef) (B : ι → Matrix m n ℝ)
    (v : n → ℝ) :
    penalty (avg w Q) (avg w B) v ≤ ∑ i, w i * penalty (Q i) (B i) v := by
  rw [← sub_nonneg, ← average_identity w hw hw' Q hQ B v]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ?_
  simpa only [star_trivial] using (hQ i).posSemidef.dotProduct_mulVec_nonneg
    (solve (Q i) (B i) v - solve (avg w Q) (avg w B) v)

#print axioms average_identity
#print axioms average_penalty
end WitsExt.Variation
