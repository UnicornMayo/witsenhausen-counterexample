import PriceVector
import PackedDot
import PackedSource
import MassGrid

namespace Packed
open Grid PackedNat AppendixC.Source.Split
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
def weighted (i x : Nat) := lane 64 (x * massVec i) 399
def wingFast (i n : Nat) : Int :=
  (weighted i (pmax 64 400 (discounts i n) (wingVec n)):Int) -
    weighted i (broadcast 64 400 280000000)
def rightFast (i n : Nat) := low * massV i - wingFast i n

lemma weighted_formula {i x : ℕ} (hi : i < 961)
    (hx : ∀ j < 400, lane 64 x j ≤ 980000000) :
    (weighted i x : ℤ) = ∑ j ∈ Finset.range 400, (lane 64 x j : ℤ) * nodeMass data i (j+1) := by
  have hd := lane_dot (by decide) (by decide) hx (fun _ hk => mass_lane_le hi hk) (by decide)
  rw [weighted,show 399 = 400-1 by rfl,hd,Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.cast_mul,mass_lane hi (Finset.mem_range.mp hj)]

lemma wingUpper {j n : ℕ} (hn : n < 38) (hj : j < 400) :
    lane 64 (wingVec n) j ≤ 280000000 := by
  have hu := wing_cap_low (radius n) (j+1)
  have he := wing_lane hn hj
  unfold high at he
  unfold low at hu
  omega

lemma wingMax {i n j : ℕ} (hn : n < 38) (hj : j < 400) :
    lane 64 (pmax 64 400 (discounts i n) (wingVec n)) j =
    max (lane 64 (discounts i n) j) (lane 64 (wingVec n) j) :=
  lane_pmax (by decide) hj (fun _ hk => (discount_le hn hk).trans_lt (by decide))
    (fun _ hk => (wingUpper hn hk).trans_lt (by decide))

lemma wing_correct (i : Pos) (n : Mark) :
    wingFast i.val n.val = (arm data i.val n.val).wing := by
  have hh (j : ℕ) (hj : j < 400) := wingMax (i:=i.val) n.isLt hj
  have hx (j : ℕ) (hj : j < 400) :
      lane 64 (pmax 64 400 (discounts i.val n.val) (wingVec n.val)) j ≤ 980000000 := by
    rw [hh j hj]
    exact max_le (discount_le n.isLt hj) ((wingUpper n.isLt hj).trans (by decide))
  have hb (j : ℕ) (hj : j < 400) : lane 64 (broadcast 64 400 280000000) j = 280000000 :=
    lane_broadcast (by decide) hj (by decide)
  have hy (j : ℕ) (hj : j < 400) :
      lane 64 (broadcast 64 400 280000000) j ≤ 980000000 := (hb j hj).le.trans (by decide)
  rw [wingFast,weighted_formula i.isLt hx,weighted_formula i.isLt hy,
      ← Finset.sum_sub_distrib,arm_wing,wingAt,Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [hh _ hj',hb _ hj',← sub_mul,wingTerm,Nat.add_comm 1 j]
  apply congrArg (· * nodeMass data i.val (j+1))
  rw [Nat.cast_max,discount_lane n.isLt hj',wing_lane n.isLt hj']
  have he := discount_lane (i:=i.val) n.isLt hj'
  unfold high at *
  unfold low
  omega

lemma right_correct (a : V) : rightFast a.1.val a.2.val = right (make data) a := by
  rw [rightFast,right,data_mass,dataV,mass_correct _ (by omega),wing_correct]

def fastRead (i j : Nat) : Int := Packed.get i j
def height (i n : Nat) :=
  min high (if n < 25 then mark n*10000000 - fastRead (39+n) (index i 0)
    else fastRead (39+n) 0)
def wNat (i n : Nat) := Packed.get (n+1) (center i).natAbs
def feeFast (i n : Nat) : Int :=
  let W : Int := wNat i n
  let corr := fun m => ((wNat i m:Int) - W).natAbs * (mark m-mark n).natAbs * 2500000
  let u := if n == 0 || n == 25 then 0 else corr (n-1)
  let v := if n == 24 || n == 37 then 0 else corr (n+1)
  height i n * fastRead 0 (4*center i).natAbs - (W * mark n * 10000000 + (max u v : Nat))

lemma fee_correct (a : V) : feeFast a.1.val a.2.val = fee (make data) a := by
  rw [fee,dataV,arm_eq]
  have hw : Grid.weight data = fun i n => (wNat i n:ℤ) := by
    funext i n
    exact read _ _
  have he : height a.1.val a.2.val = cap data a.1.val a.2.val 0 := by
    simp only [cap,height,index,read,fastRead,Nat.cast_zero,zero_mul,mul_zero,add_zero,zero_add]
  have hm : fastRead 0 (4*center a.1.val).natAbs = mu data (4*center a.1.val) :=
    (read _ _).symm
  unfold feeFast
  rw [he,hm]
  unfold charge
  rw [hw]

lemma w_correct (a : V) : (wNat a.1.val a.2.val:Int) = ((make data).atV a).w := by
  rw [dataV,arm_eq]
  simp only [weight,wNat,read]

#print axioms right_correct
#print axioms fee_correct
end Packed
