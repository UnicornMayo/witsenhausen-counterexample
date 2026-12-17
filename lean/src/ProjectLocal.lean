import ProjectBank
import WingPacked

/-! Source profiles for the grouped short-gap comparison. The signed integer
stored in an observed lane is shifted up by 2^60. Missing entries evaluate
the defining expression, so the cache can be partial. -/
namespace Project
open Grid Packed PackedNat

def level (h : Nat) : Int :=
  if h = 0 then low else (21+(h:Int))*20000000

def dropAt (h : Nat) : Nat := 540000000 - 20000000*h

def clipped (i n h : Nat) : Nat :=
  let t := broadcast 64 400 (dropAt h)
  pmax 64 400 (discounts i n) t - t

def compute (i n h : Nat) : Int :=
  if h = 0 then prefixV i n + rightV i n
  else if h = 27 then prefixV i n + high * massV i - discV i n
  else prefixV i n + level h * massV i - weighted i (clipped i n h)

def localV (i n h : Nat) : Int :=
  let z := lane 64 (cache i h) n
  if z = 0 then compute i n h else (z:Int) - 1152921504606846976

theorem localV_known {i n h : Nat} (hc : lane 64 (cache i h) n ≠ 0) :
    localV i n h = (lane 64 (cache i h) n : Int) - 1152921504606846976 := by
  simp only [localV,ite_eq_right hc]

end Project
