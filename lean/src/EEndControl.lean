import XContinueGeneral
import EEndHeatValid

/-! Instantiate the matching intervals with the Gaussian heat coefficients.
The control saving now follows from the comparison for arbitrary fields. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes

def A (z : ℝ) := (N z-z)*∫ x, (N z-z-x)*Heat.w (N z-z) (L z) x
def alpha (z : ℝ) := Heat.alpha (N z-z) (L z)
def beta (z : ℝ) := Heat.beta (N z-z) (L z)

def ctrl (z : ℝ) := 0.04*∫ x, (x-z)^2 ∂group z
def saving (z : ℝ) := 0.08*(N z-z)*(excess (right z)+(R z-(N z-z)/2)*tail (right z))

end AppendixE.End.Ref

namespace WitsExt.Continuation
open AppendixE.End.Ref

def gaussian : Field where
  R := R
  N := N
  pos z := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3.244) (AppendixE.End.Ref.floor z)
  matching := step
  A := A
  alpha := alpha
  beta := beta
  target := 0.16691

end WitsExt.Continuation

namespace AppendixE.End.Ref
open WitsExt.Continuation (gaussian)

theorem split (z : ℝ) : ctrl z + keep (right z) z = keep (left z) z :=
  gaussian.split z

theorem saving_eq (z : ℝ) : keep (right z) z - keep (right z) (N z) = saving z :=
  gaussian.saving_eq z

theorem saves {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 45) : 0 ≤ saving z :=
  gaussian.nonnegative_saving (z := z) (by rw [add_comm]; exact midpoint hl hu)

theorem three_control {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 26) :
    ctrl (N z) + ctrl (N (N z)) + ctrl (N (N (N z))) ≤ keep (right z) (N z) - saving (N z) := by
  have hy : 7.30 ≤ N (N z) := by linarith [gap_lower z,gap_lower (N z)]
  exact gaussian.actions (z := z) (by rw [add_comm]; exact midpoint hy (top₂ (top₁ hu)))

#print axioms three_control
end AppendixE.End.Ref
