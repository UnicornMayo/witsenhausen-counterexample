import RayFloor

namespace RayFloor.Hint

set_option maxRecDepth 6000
set_option maxHeartbeats 200000000

def test (i : Nat) :=
  if i < count then
    let v := tag i
    Nat.beq (val i) (exactCost (v/4) (v/2%2) (v%2) S (arg i))
  else true

def block (b : Nat) := (List.range 128).all fun j => test (128*b+j)
def Checked (n : Nat) : Prop := ∀ i < n, block i = true

private theorem next_one {n : Nat} (h : block n = true)
    (hp : Checked n) : Checked (n+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
  · exact hp i h'
  · exact h'.symm ▸ h

theorem checked : Checked 57 := by
  iterate 57
    apply next_one
    decide +kernel
  exact fun _ h => (Nat.not_lt_zero _ h).elim

theorem correct {i k l r : Nat} (hi : i < count)
    (ht : tag i = code k l r) (hl : l < 2) (hr : r < 2) :
    val i = exactCost k l r S (arg i) := by
  have hb := checked (i/128) (by unfold count at hi; omega)
  have h := List.all_eq_true.mp hb (i%128) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at h
  simp only [test, ite_eq_left hi, Nat.beq_eq, ht] at h
  unfold code at h
  rw [show (4*k+2*l+r)/4 = k by omega,
      show (4*k+2*l+r)/2%2 = l by omega,
      show (4*k+2*l+r)%2 = r by omega] at h
  exact h

#print axioms correct
end RayFloor.Hint
