import EEndAlpha0
import EEndAlpha1
import EEndAlpha2
import EEndAlpha5

/-! Stiffness of the exact nominal predictor and its two bounds. -/
noncomputable section
namespace AppendixE.End.Ref
open Set
set_option maxHeartbeats 2400000

theorem stiffness_pos {z : ℝ} (hz : z ∈ Icc (0:ℝ) 26) :
    1.11112 ≤ stiffness z := by
  suffices 0.07112 ≤ alpha z+alpha (-z) by unfold stiffness;linarith
  rcases _root_.le_total z 1.1 with h|h0
  · exact Log.row0 ⟨hz.1,h⟩
  rcases _root_.le_total z 2.65 with h|h1
  · exact Log.row1 ⟨h0,h⟩
  rcases _root_.le_total z 5.25 with h|h2
  · exact Log.row2 ⟨h1,h⟩
  rcases _root_.le_total z 7.55 with h|h3
  · exact Log.row3 ⟨h2,h⟩
  rcases _root_.le_total z 9.45 with h|h4
  · exact Log.row4 ⟨h3,h⟩
  rcases _root_.le_total z 11.15 with h|h5
  · exact Log.row5 ⟨h4,h⟩
  rcases _root_.le_total z 14.5 with h|h6
  · exact Log.row6 ⟨h5,h⟩
  rcases _root_.le_total z 19.35 with h|h7
  · exact Log.row7 ⟨h6,h⟩
  rcases _root_.le_total z 24.25 with h|h8
  · exact Log.row8 ⟨h7,h⟩
  rcases _root_.le_total z 25.85 with h|h9
  · exact Log.row9 ⟨h8,h⟩
  exact Log.row10 ⟨h9,hz.2⟩

theorem stiffness26 {z : ℝ} (hz : |z| ≤ 26) : 1.11112 ≤ stiffness z := by
  rw [abs_le] at hz
  rcases _root_.le_total 0 z with h|h
  · exact stiffness_pos ⟨h,hz.2⟩
  rw [← neg_stiffness z]
  exact stiffness_pos ⟨neg_nonneg.mpr h,by linarith [hz.1]⟩

theorem k_bound {z : ℝ} (hz : |z| ≤ 26) : |k z| ≤ 0.036 := by
  have h := stiffness26 hz
  have hp : 0 < stiffness z := by linarith
  unfold k
  rw [abs_of_pos (by positivity),div_le_iff₀ hp]
  linarith

theorem referenceBounds : Price.nominalPredictor.ReferenceBounds :=
  fun _ hz => ⟨Shape.centered hz, k_bound hz⟩

#print axioms stiffness26
#print axioms referenceBounds
end AppendixE.End.Ref
