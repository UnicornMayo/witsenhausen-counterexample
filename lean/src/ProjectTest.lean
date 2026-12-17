import ProjectLocal
namespace Project
open PackedNat SourceKernel
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def cell (i h row n : Nat) : Bool :=
  let z := lane 64 row n
  z == 0 || decide (z < 3*2^60 ∧ (z:Int)-1152921504606846976 = compute i n h)

def matchRow (i h : Nat) : Bool :=
  let r := cache i h
  r == 0 || every (cell i h r) 0 38

def matchPosition (i : Nat) : Bool := every (matchRow i) 0 28

lemma match_cell {i n h : ℕ} (hn : n < 38) (hh : h ≤ 27)
    (hc : matchPosition i = true) :
    lane 64 (cache i h) n < 3*2^60 ∧ localV i n h = compute i n h := by
  have hr : matchRow i h = true := run hc h (by omega) (by omega)
  have hn' : cell i h (cache i h) n = true := by
    simp only [matchRow,Bool.or_eq_true,beq_iff_eq] at hr
    rcases hr with hz|ht
    · simp only [cell,hz,lane,Nat.zero_shiftRight,Nat.zero_mod,beq_self_eq_true,Bool.true_or]
    exact run ht n (by omega) hn
  simp only [cell,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hn'
  unfold localV
  dsimp only
  split
  next h0 => exact ⟨by rw [h0]; decide,rfl⟩
  next h0 => exact hn'.resolve_left h0
end Project
