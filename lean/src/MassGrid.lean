import Hints
import ShapeBridge
namespace Packed
open Grid AppendixC.Source.Split
set_option maxRecDepth 8000
set_option maxHeartbeats 0

def add4 (i : ℕ) := ((List.range 4).map (fun j => (amount (4*i+j+1):ℤ))).sum
def massStep (i : ℕ) := decide (massV i = add4 i + massV (i+1))
theorem mass_valid : (List.range 960).all massStep = true ∧ massV 960 = 0 := by decide +kernel

lemma mass_step (i : ℕ) (hi : i < 960) :
    massRight data i = add4 i + massRight data (i+1) := by
  rw [mass_right,mass_right]
  have h := Finset.sum_Ico_consecutive (globalMass data)
    (show 4*i+1 ≤ 4*(i+1)+1 by omega) (show 4*(i+1)+1 ≤ 3841 by omega)
  rw [← h, Finset.sum_Ico_eq_sum_range]
  rw [show 4*(i+1)+1-(4*i+1)=4 by omega]
  apply congrArg (· + ∑ u ∈ Finset.Ico (4*(i+1)+1) 3841, globalMass data u)
  rw [add4, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold globalMass mu amount
  rw [read,show 4*i+1+j = 4*i+j+1 by omega]

lemma mass_correct (i : ℕ) (hi : i ≤ 960) : massV i = massRight data i := by
  induction hi using Nat.decreasingInduction with
  | self => rw [mass_valid.2,mass_right]; simp
  | of_succ i hi ih =>
    have h := List.all_eq_true.mp mass_valid.1 i (List.mem_range.mpr hi)
    rw [mass_step i hi,← ih]
    exact of_decide_eq_true h
#print axioms mass_correct
end Packed
