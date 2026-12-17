import PackedSource
import PackedDot
import PriceVector

/-!
The split of a capped source gap is computed from the two packed
discounts. A truncated product then gives the exact signed-integer
prefix at any requested split. Lane 0 is the first facing node.
-/
namespace Packed
open PackedNat Grid AppendixC.Source.Split
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

/-- Lanes above a clipped word vanish. -/
lemma lane_above {x w b j : ℕ} (hx : x < span w b) (hb : b ≤ j) :
    lane w x j = 0 := by
  rw [span_eq] at hx
  have h := hx.trans_le (Nat.pow_le_pow_right (Nat.two_pow_pos w) hb)
  rw [lane_eq,Nat.div_eq_of_lt h,Nat.zero_mod]

/-- A one-based positive index gives the discount from the constant cap.
All indices beyond 320 use the last price of the executable row. -/
lemma offset_price (i : Nat) (n : Mark) {u : Nat} (hu : 0 < u) :
    (lane 64 (discounts i n.val) (u-1) : Int) =
      high - val (arm data i n.val).price u := by
  by_cases h : u ≤ 320
  · rw [discount_lane n.isLt (by omega),Nat.sub_add_cancel hu,arm_price _ _ _ _ h]
  have hsmall : discounts i n.val < span 64 320 :=
    Nat.mod_lt _ (by rw [span_eq]; positivity)
  rw [lane_above hsmall (by omega),(row_good (row i n)).tail (by omega)]
  simp

/-- In a tie the left price is used, as in Grid.bisect. -/
def packedBisect (x y w : Nat) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | s+1,l,h =>
    if h ≤ l+1 then l else
    let u := (l+h)/2
    if lane 64 y (w-u-1) ≤ lane 64 x (u-1) then packedBisect x y w s u h
    else packedBisect x y w s l u

def fastCut (i n j m k : Nat) :=
  packedBisect (discounts i n) (discounts j m) (4*k) 10 15 (4*k-15)

lemma compare_discounts (i j : Nat) (n m : Mark) {w u : Nat}
    (hu : 0 < u) (hw : u < w) :
    lane 64 (discounts j m.val) (w-u-1) ≤ lane 64 (discounts i n.val) (u-1) ↔
      val (arm data i n.val).price u ≤ val (arm data j m.val).price (w-u) := by
  rw [← Int.ofNat_le,offset_price j m (by omega),offset_price i n hu]
  omega

lemma bisect_correct (i j : Nat) (n m : Mark) (w s l h : Nat)
    (hl : 0 < l) (hw : h < w) :
    packedBisect (discounts i n.val) (discounts j m.val) w s l h =
      Grid.bisect (Grid.arm data i n.val).price (Grid.arm data j m.val).price w s l h := by
  induction s generalizing l h with
  | zero => rfl
  | succ s ih =>
    rw [packedBisect,Grid.bisect]
    by_cases he : h ≤ l+1
    · simp only [ite_eq_left he]
    simp only [ite_eq_right he]
    let u := (l+h)/2
    have h1 : 0 < u := by unfold u; omega
    have h2 : u < w := by unfold u; omega
    have hc := compare_discounts i j n m h1 h2
    unfold val at hc
    by_cases hq : lane 64 (discounts j m.val) (w-u-1) ≤ lane 64 (discounts i n.val) (u-1)
    · rw [ite_eq_left hq,ite_eq_left (hc.mp hq)]
      exact ih _ _ h1 hw
    · rw [ite_eq_right hq,ite_eq_right (mt hc.mpr hq)]
      exact ih _ _ hl h2

theorem cut_correct (i j : Nat) (n m : Mark) {k : Nat} (h : 72 ≤ k) (_hs : k < 160) :
    fastCut i n.val j m.val k =
      Grid.bisect (Grid.arm data i n.val).price (Grid.arm data j m.val).price
        (4*k) 10 15 (4*k-15) :=
  bisect_correct i j n m _ _ _ _ (by decide) (by omega)

theorem cut_bounds (i j : Nat) (n m : Mark) {k : Nat} (h : 72 ≤ k) (hs : k < 160) :
    15 ≤ fastCut i n.val j m.val k ∧ fastCut i n.val j m.val k < 4*k-15 := by
  rw [cut_correct i j n m h hs]
  have hv := bracket_at (row_good (row i n)) (row_good (row j m)) (w:=4*k)
    (by omega) (by omega)
  exact ⟨hv.1,hv.2.1⟩

def shortDisc (i n b : Nat) : Nat :=
  lane 64 ((discounts i n % span 64 b) * massVec i) 399

lemma clip_discount (i : Nat) (n : Mark) (b : Nat) {u : Nat} (_hu : u < 400) :
    lane 64 (discounts i n.val % span 64 b) u =
      if u < b then lane 64 (discounts i n.val) u else 0 := by
  split
  next h => exact lane_clip h
  next h => exact lane_above (Nat.mod_lt _ (by rw [span_eq]; positivity)) (le_of_not_gt h)

lemma shortDisc_sum (i : Pos) (n : Mark) {b : Nat} (hb : b ≤ 320) :
    shortDisc i.val n.val b =
      ∑ u ∈ Finset.range b, lane 64 (discounts i.val n.val) u *
        lane 64 (massVec i.val) (399-u) := by
  have hx (u : Nat) (hu : u < 400) :
      lane 64 (discounts i.val n.val % span 64 b) u ≤ 980000000 := by
    rw [clip_discount i.val n _ hu]
    split
    · exact discount_le n.isLt hu
    · exact Nat.zero_le _
  have hy (u : Nat) (hu : u < 400) := mass_lane_le i.isLt hu
  have hh := lane_dot (by decide : 0 < 64) (by decide : 0 < 400) hx hy (by decide)
  change shortDisc i.val n.val b =
    ∑ u ∈ Finset.range 400, lane 64 (discounts i.val n.val % span 64 b) u *
      lane 64 (massVec i.val) (399-u) at hh
  rw [hh]
  symm
  calc
    _ = ∑ u ∈ Finset.range b, lane 64 (discounts i.val n.val % span 64 b) u *
          lane 64 (massVec i.val) (399-u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' := Finset.mem_range.mp hu
      rw [lane_clip hu']
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro u hu hn
      have he : b ≤ u := le_of_not_gt (mt Finset.mem_range.mpr hn)
      rw [clip_discount _ _ _ (Finset.mem_range.mp hu),ite_eq_right (not_lt_of_ge he),zero_mul]

theorem shortDisc_eq (i : Pos) (n : Mark) {b : Nat} (hb : b ≤ 320) :
    (shortDisc i.val n.val b : Int) = ((Grid.arm data i.val n.val).disc[b]?.getD 0) := by
  rw [shortDisc_sum i n hb,arm_disc _ _ _ _ hb,discAt,
      Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel,Nat.cast_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_range.mp hu
  have h4 : u < 400 := by omega
  rw [Nat.cast_mul,discount_lane n.isLt h4,mass_lane i.isLt h4,add_comm 1 u]
  rfl

#print axioms cut_correct
#print axioms cut_bounds
#print axioms shortDisc_eq
end Packed
