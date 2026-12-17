import PriceData
import ShapeBridge
import PackedMask

/-! Packed vectors of discounts from the constant cap. Lane j records
the state node j+1 to the right of a site on the site grid. -/
namespace Packed
open PackedNat Grid AppendixC.Source.Split
set_option exponentiation.threshold 1000
set_option maxHeartbeats 1500000

theorem vok {n b : ℕ} (hn : n < 38) (hb : b < 2) : vectorOK n b = true := by
  have h : vectorOK n 0 = true ∧ vectorOK n 1 = true := by
    interval_cases n
    · exact vok0
    · exact vok1
    · exact vok2
    · exact vok3
    · exact vok4
    · exact vok5
    · exact vok6
    · exact vok7
    · exact vok8
    · exact vok9
    · exact vok10
    · exact vok11
    · exact vok12
    · exact vok13
    · exact vok14
    · exact vok15
    · exact vok16
    · exact vok17
    · exact vok18
    · exact vok19
    · exact vok20
    · exact vok21
    · exact vok22
    · exact vok23
    · exact vok24
    · exact vok25
    · exact vok26
    · exact vok27
    · exact vok28
    · exact vok29
    · exact vok30
    · exact vok31
    · exact vok32
    · exact vok33
    · exact vok34
    · exact vok35
    · exact vok36
    · exact vok37
  interval_cases b
  · exact h.1
  · exact h.2

lemma shifted (x j k : ℕ) : lane 64 (x >>> (64*k)) j = lane 64 x (k+j) := by
  rw [lane_eq,lane_eq,Nat.shiftRight_eq_div_pow,Nat.pow_mul,Nat.div_div_eq_div_mul,Nat.pow_add]

def offset (i n : ℕ) := if n < 25 then min 448 (i-256) else 0
def correction (i n : ℕ) :=
  let u := offset i n
  (sourceVec n (u%2) >>> (64*(u/2))) % span 64 320

lemma correction_lane {n j : ℕ} (i : ℕ) (hn : n < 38) (hj : j < 320) :
    lane 64 (correction i n) j = gain n (if n < 25 then index i (j+1) else j+1) ∧
    lane 64 (correction i n) j < 2000000000 := by
  have hb : offset i n % 2 < 2 := Nat.mod_lt _ (by decide)
  have hx : offset i n / 2 + j < count n := by unfold offset count; split <;> omega
  have H := List.all_eq_true.mp (vok hn hb) _ (List.mem_range.mpr hx)
  simp only [decide_eq_true_eq] at H
  have he : targetIndex n (offset i n % 2) (offset i n / 2 + j) =
      (if n < 25 then index i (j+1) else j+1) := by
    unfold targetIndex index offset center
    split <;> omega
  rw [he] at H
  unfold correction
  dsimp only
  rw [lane_clip hj,shifted]
  exact H

lemma square_lane {j : ℕ} (hj : j < 320) : lane 64 squares j = 12500*((j+1)*(j+1)) :=
  of_decide_eq_true (List.all_eq_true.mp squaresOK.1 j (List.mem_range.mpr hj))

lemma square_small (j : ℕ) (hj : j < 320) : lane 64 squares j < 2^(64-1) := by
  rw [square_lane hj]
  have h : j+1 ≤ 320 := hj
  have := Nat.mul_le_mul h h
  omega

def rawA (i n : ℕ) :=
  broadcast 64 320 (960000000 - 10000000*n) + correction i n

lemma rawA_lane {n j : ℕ} (i : ℕ) (hn : n < 25) (hj : j < 320) :
    lane 64 (rawA i n) j = 960000000 - 10000000*n + gain n (index i (j+1)) ∧
    lane 64 (rawA i n) j < 2^(64-1) := by
  have ha := show 960000000 - 10000000*n < 2^64 by omega
  have hb (u : ℕ) (hu : u < 320) := correction_lane i (by omega : n < 38) hu
  have hd : ∀ u < 320, lane 64 (broadcast 64 320 (960000000 - 10000000*n)) u +
      lane 64 (correction i n) u < 2^64 := by
    intro u hu
    rw [lane_broadcast (by decide) hu ha]
    have := (hb u hu).2
    omega
  rw [rawA,lane_add hj hd,lane_broadcast (by decide) hj ha]
  have he := hb j hj
  rw [ite_eq_left hn] at he
  exact ⟨by rw [he.1],by have := he.2; omega⟩

def discounts (i n : ℕ) :=
  (if n < 25 then pmax 64 320 (rawA i n) squares - squares
   else pmax 64 320 (broadcast 64 320 960000000) (correction i n) - correction i n) %
    span 64 320

lemma saturate {x y j : ℕ} (hj : j < 320) (hy : y < span 64 320)
    (h : ∀ k < 320, lane 64 x k < 2^(64-1)) (h' : ∀ k < 320, lane 64 y k < 2^(64-1)) :
    lane 64 (pmax 64 320 x y - y) j = lane 64 x j - lane 64 y j := by
  have hm (k : ℕ) (hk : k < 320) := @lane_pmax 64 320 x y k (by decide) hk h h'
  rw [lane_sub hj hy (fun k hk => by rw [hm k hk]; exact le_max_right _ _),hm j hj]
  omega

lemma discount_lane {i n j : ℕ} (hn : n < 38) (hj : j < 400) :
    (lane 64 (discounts i n) j : ℤ) = high - nodeCap data i n (j+1) := by
  by_cases hu : j < 320
  · rw [nodeCap,ite_eq_left (by omega),discounts,lane_clip hu]
    by_cases ha : n < 25
    · rw [ite_eq_left ha,saturate hu squaresOK.2 (fun k hk => (rawA_lane i ha hk).2)
        square_small, (rawA_lane i ha hu).1, square_lane hu]
      have h : cap data i n (j+1) = min 960000000
          ((n:ℤ)*10000000 + (↑(j+1:ℕ):ℤ)*(↑(j+1:ℕ):ℤ)*12500 - gain n (index i (j+1))) := by
        simp [cap,ha,mark,read,gain,index,high]
      rw [h,high,← Int.natCast_mul (j+1) (j+1)]
      omega
    · have hv (k : ℕ) (hk : k < 320) : lane 64 (broadcast 64 320 960000000) k < 2^(64-1) := by
        rw [lane_broadcast (by decide) hk (by decide)]
        decide
      have hw (k : ℕ) (hk : k < 320) : lane 64 (correction i n) k < 2^(64-1) :=
        (correction_lane i hn hk).2.trans (by decide)
      have hc : correction i n < span 64 320 := Nat.mod_lt _ (by rw [span_eq]; positivity)
      rw [ite_eq_right ha,saturate hu hc hv hw,lane_broadcast (by decide) hu (by decide),
        (correction_lane i hn hu).1,ite_eq_right ha]
      have h : cap data i n (j+1) = min 960000000 (gain n (j+1):ℤ) := by
        simp [cap,ha,read,gain,high]
      rw [h,high]; omega
  · have h : discounts i n < span 64 320 := Nat.mod_lt _ (by rw [span_eq]; positivity)
    have he : discounts i n / (2^64)^j = 0 := by
      apply Nat.div_eq_of_lt
      rw [span_eq] at h
      exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [lane_eq,he,Nat.zero_mod,nodeCap,ite_eq_right (by omega)]
    simp

lemma discount_le {i n j : ℕ} (hn : n < 38) (hj : j < 400) :
    lane 64 (discounts i n) j ≤ 980000000 := by
  have h := discount_lane (i:=i) hn hj
  by_cases hi : i < 961
  · have hlow := (source_shape shape_check ⟨i,hi⟩ ⟨n,hn⟩).2.2 (j+1)
    change -20000000 ≤ nodeCap data i n (j+1) at hlow
    unfold high at h
    omega
  · have he : discounts i n = discounts 960 n := by
      have e : offset i n = offset 960 n := by unfold offset; split <;> omega
      simp only [discounts,rawA,correction,e]
    rw [he]
    have hlow := (source_shape shape_check ⟨960,by decide⟩ ⟨n,hn⟩).2.2 (j+1)
    change -20000000 ≤ nodeCap data 960 n (j+1) at hlow
    have hv := discount_lane (i:=960) hn hj
    unfold high at hv
    omega

#print axioms discount_lane
#print axioms discount_le
end Packed
