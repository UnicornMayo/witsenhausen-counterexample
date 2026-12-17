import WordRates

namespace SampleNat.Rates
set_option maxRecDepth 4096
set_option maxHeartbeats 60000000

def check (k : Nat) : Bool :=
  (List.range 2).all fun l => (List.range 65).all fun q =>
    let first := 77+65*(k-72)
    Nat.beq (lane (left k l) q) (Packed.get (first+q) l) &&
    Nat.beq (lane (right k l) q) (Packed.get (first+64-q) l)

def Checked (n : Nat) : Prop := ∀ i < n, check (i+72) = true
private theorem next_one {n : Nat} (h : check (n+72) = true)
    (hp : Checked n) : Checked (n+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
  · exact hp i h'
  · exact h'.symm ▸ h

theorem checked : Checked 88 := by
  iterate 88
    apply next_one
    decide +kernel
  exact fun _ h => (Nat.not_lt_zero _ h).elim

theorem lookup {k l q : Nat} (hk : 72 ≤ k) (hu : k < 160) (hl : l < 2) (hq : q < 65) :
    lane (left k l) q = Packed.get (77+65*(k-72)+q) l ∧
    lane (right k l) q = Packed.get (77+65*(k-72)+64-q) l := by
  have h := checked (k-72) (by omega)
  rw [Nat.sub_add_cancel hk] at h
  have hh := List.all_eq_true.mp h l (List.mem_range.mpr hl)
  have hr := List.all_eq_true.mp hh q (List.mem_range.mpr hq)
  simp only [Bool.and_eq_true, Nat.beq_eq] at hr
  exact hr

#print axioms lookup
end SampleNat.Rates
