import PackedSourceData
import PackedLane
import SourceArm

/-!
The bank stores the source mass at node 2320-k in lane k, with
zero padding on the omitted part of the source. A site position i
corresponds to state mesh node 4i-1920. Thus a right-facing offset
j+1 occupies lane 399-j of the extracted block.
-/
namespace Packed
open PackedNat AppendixC.Source.Split

def massVec (i : Nat) : Nat :=
  (massBank >>> (64*(3840-4*i))) % span 64 400

theorem mass_small (i : Nat) : massVec i < span 64 400 := by
  apply Nat.mod_lt
  rw [span_eq]
  positivity

lemma mass_digit {i j : Nat} (_hi : i < 961) (hj : j < 400) :
    lane 64 (massVec i) j = rawLane massBank (3840-4*i+j) := by
  unfold massVec
  rw [lane_clip hj,lane,rawLane,← Nat.shiftRight_add,Nat.mul_add 64]
  
lemma mass_fact {k : Nat} (hk : k < 4240) :
    rawLane massBank k = get 0 ((2320:Int)-k).natAbs ∧
      rawLane massBank k ≤ 2000000 := by
  have hh := massTestsAll k (Nat.zero_le _) hk
  exact of_decide_eq_true hh

theorem mass_lane_le {i j : Nat} (hi : i < 961) (hj : j < 400) :
    lane 64 (massVec i) j ≤ 2000000 := by
  rw [mass_digit hi hj]
  exact (mass_fact (by omega : 3840-4*i+j < 4240)).2

theorem mass_lane {i j : Nat} (hi : i < 961) (hj : j < 400) :
    (lane 64 (massVec i) (399-j):Int) = nodeMass data i (j+1) := by
  have hk : 3840-4*i+(399-j) < 4240 := by omega
  have he : (2320:Int)-((3840-4*i+(399-j):Nat):Int) = 4*Grid.center i+((j+1:Nat):Int) := by
    unfold Grid.center; omega
  rw [mass_digit hi (show 399-j < 400 by omega),(mass_fact hk).1,he]
  unfold nodeMass Grid.mu
  exact (read 0 _).symm

theorem wing_small {n : Nat} (hn : n < 38) : wingVec n < span 64 400 := by
  have hh : goodWing n = true := wingTestsAll n (Nat.zero_le _) hn
  rw [goodWing,Bool.and_eq_true] at hh
  exact of_decide_eq_true hh.1

theorem wing_lane {n j : Nat} (hn : n < 38) (hj : j < 400) :
    (lane 64 (wingVec n) j : Int) =
      max 0 (Grid.high - wingPrice (Grid.radius n) (j+1)) := by
  have hh : goodWing n = true := wingTestsAll n (Nat.zero_le _) hn
  rw [goodWing,Bool.and_eq_true] at hh
  exact of_decide_eq_true (SourceKernel.run hh.2 j (Nat.zero_le _) hj)

#print axioms mass_lane
#print axioms wing_lane
end Packed
