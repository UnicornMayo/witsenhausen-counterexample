import PrimitiveSound
import SourceIntegral
import Receipts

namespace SourceBox
open Real
set_option maxHeartbeats 800000

theorem enclosure_G (i : Int) : Contains (primitive (cache one) i) (G i) := by
  unfold primitive G
  rw [fetch_cache]
  split
  · simpa only [zero_sub] using box_sub box_zero (bound_one i.natAbs)
  · exact bound_one _

theorem enclosure_F (i : Int) : Contains (pdf (cache value) i) (F i) := by
  unfold pdf
  rw [fetch_cache]
  exact bound_value _

theorem enclosure_half (i b : Int) :
    Contains (hatHalf (cache one) (cache value) i b) (realHalf i b) := by
  unfold hatHalf realHalf
  apply box_add
  · exact box_mul _ (box_sub (enclosure_G _) (enclosure_G _))
  · simpa only [Int.cast_ofNat] using
      box_mul 400 (box_sub (enclosure_F (5*i+5*b)) (enclosure_F (5*i)))

theorem enclosure_hat (i : Nat) :
    Contains (hat (cache one) (cache value) i) (realHat i) := by
  unfold hat realHat
  apply box_add (enclosure_half _ _)
  split
  · exact enclosure_half _ _
  · exact box_zero

theorem enclosure_weight (i n : Nat) :
    Contains (weight (cache one) i n) (realWeight i n) :=
  box_sub (enclosure_G _) (enclosure_G _)

def Accurate (data : Grid.Rows) : Prop :=
    (∀ i : ℕ, i ≤ 1600 → 0 ≤ Grid.readAt data 0 i ∧
       ⌊2000000000*realHat i/√(2*π)⌋ = Grid.readAt data 0 i) ∧
    (∀ n : ℕ, n < 38 → ∀ i : ℕ, i ≤ 480 → 0 ≤ Grid.readAt data (n+1) i ∧
       ⌊2000000000*Tilt.mass ((i:ℝ)/100)
         (Tilt.vertexRadius (decide (n<25)) (Grid.mark n))/√(2*π)⌋ = Grid.readAt data (n+1) i)

theorem verify_sound {data : Grid.Rows} (h : verify data = true) : Accurate data := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  constructor
  · intro i hi
    exact integer (enclosure_hat i) (h.1 i (by omega))
  · intro n hn i hi
    rw [← realWeight_eq]
    exact integer (enclosure_weight i n) (h.2 n hn i (by omega))

theorem actual_source [Grid.Receipts] : Accurate Grid.inputs := Grid.Receipts.source_check

#print axioms verify_sound
#print axioms actual_source
end SourceBox
