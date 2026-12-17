import MiddleCheck
namespace Middle
set_option maxRecDepth 18000
set_option maxHeartbeats 100000000

theorem low_ordered : ordered lowP = true := by decide +kernel
theorem high_ordered : ordered highP = true := by decide +kernel
theorem radii : offsets = true := by decide +kernel

def Checked (n : Nat) : Prop := ∀ i < n, block i = true
private theorem include_last {n : Nat} (h : block n = true) (hp : Checked n) :
    Checked (n+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
  · exact hp i h'
  · exact h'.symm ▸ h

theorem checked : Checked 89 := by
  iterate 89
    apply include_last
    decide +kernel
  exact fun _ h => (Nat.not_lt_zero _ h).elim

#print axioms checked
end Middle
