import ProjectMasks

namespace Project
open PackedNat
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {n0 n1 w d z j A x0 x1 U V : Nat}
lemma copies_small (hx : x0 < 2^63) (k) (hk : k < 38) :
    lane 64 (copies x0) k < 2^63 := by
  rw [copies_lane hk (by omega)]; exact hx

lemma rowMask_ok
    (hj : j < 38) (hl : n0 ≤ j) (hr : j ≤ n1)
    (hw : ∀ k < 38, lane 64 w k < 2^30)
    (hd : ∀ k < 38, lane 64 d k < 2^60)
    (hz : ∀ k < 38, lane 64 z k < 3*2^60)
    (hA : A ≤ 5368709120)
    (h₀ : x0 < 2^30) (h₁ : x1 < 2^30)
    (hU : U < 2^62) (hV : V < 2^62)
    (h : Nat.beq (Nat.land (rowMask w d z A x0 x1 U V) (mask n0 n1)) (mask n0 n1) = true) :
    x0 ≤ lane 64 w j ∧ lane 64 w j ≤ x1 ∧ lane 64 z j ≠ 0 ∧
    U ≤ lane 64 z j + A * lane 64 w j ∧
    lane 64 d j + V ≤ lane 64 z j + A * lane 64 w j := by
  have gh := flags_set hj hl hr h
  unfold rowMask at gh
  obtain ⟨h1,hrest⟩ := and_extract gh
  obtain ⟨h2,hrest⟩ := and_extract hrest
  obtain ⟨h3,hrest⟩ := and_extract hrest
  obtain ⟨h4,h5⟩ := and_extract hrest
  have w' (k : Nat) (hk : k < 38) : lane 64 w k < 2^63 := (hw _ hk).trans (by decide)
  have z' (k : Nat) (hk : k < 38) : lane 64 z k < 2^63 := (hz _ hk).trans (by decide)
  have o' (k : Nat) (hk : k < 38) : lane 64 unit38 k < 2^63 := by
    rw [unit_eq, lane_ones (by decide) hk]; decide
  have H1 := comparison hj w' (copies_small (h₀.trans (by decide))) h1
  have H2 := comparison hj (copies_small (h₁.trans (by decide))) w' h2
  have H3 := comparison hj z' o' h3
  rw [copies_lane hj (by omega)] at H1 H2
  rw [unit_eq,lane_ones (by decide) hj] at H3
  have hc (k) (hk : k < 38) : lane 64 w k * A + lane 64 z k < 2^63 := by
    have := Nat.mul_le_mul (hw _ hk).le hA
    have := hz _ hk
    omega
  have he (k) (hk : k < 38) : lane 64 (z + w*A) k = lane 64 w k * A + lane 64 z k := by
    rw [Nat.add_comm, lane_mul_add hk (fun l h => (hc l h).trans (by decide))]
  have hh (k) (hk : k < 38) : lane 64 (z + w*A) k < 2^63 := by
    rw [he k hk]; exact hc _ hk
  have ht (k) (hk : k < 38) : lane 64 d k + lane 64 (copies V) k < 2^63 := by
    rw [copies_lane hk (by omega)]
    have := hd _ hk
    omega
  have hv (k) (hk : k < 38) : lane 64 (d + copies V) k < 2^63 := by
    rw [lane_add hk (fun l h => (ht l h).trans (by decide))]
    exact ht _ hk
  have H4 := comparison hj hh (copies_small (hU.trans (by decide))) h4
  have H5 := comparison hj hh hv h5
  rw [copies_lane hj (by omega)] at H4
  rw [lane_add hj (fun l h => (ht l h).trans (by decide)),copies_lane hj (by omega)] at H5
  rw [he j hj, Nat.mul_comm _ A, Nat.add_comm (A*_)] at H4 H5
  exact ⟨H1,H2,by omega,H4,H5⟩

end Project
