import Packed
import FastSamples

/-! Closed Boolean reductions use the Lean kernel. Each computation covers
both labels at one site spacing and all 65 observation offsets. -/
namespace SampleNat
set_option maxRecDepth 4096
set_option maxHeartbeats 60000000

def Checked (n : Nat) : Prop := ∀ i < n, block Packed.get i = true

private theorem include_last {n : Nat} (h : block Packed.get n = true)
    (hp : Checked n) : Checked (n+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
  · exact hp i h'
  · exact h'.symm ▸ h

theorem checked : Checked 88 := by
  iterate 88
    apply include_last
    decide +kernel
  exact fun _ h => (Nat.not_lt_zero _ h).elim

#print axioms checked
end SampleNat
