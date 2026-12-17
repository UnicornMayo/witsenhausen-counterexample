import MiddleProfile
import MiddleBlocks

namespace Middle
open Packed

def due (i n : Nat) := prefixV i n+prefixV (960-i) n-feeV (960-i) n
def lowCost (i n : Nat) := prefixV i n+rightV i n
def highCost (i n : Nat) := prefixV i n+Grid.high*massV i-discV i n

theorem from_test {i n : Nat} (h : localTest i n = true) :
    0 ≤ due i n ∧
    Good lowP i (9*i+offset n) (lowCost i n) (due i n) ∧
    Good highP i i (highCost i n) (due i n) := by
  simp only [localTest, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨hd,hl⟩,hh⟩ := h
  have d : ((hint i n+hint (960-i) n:Nat):Int)-(biasN+hint (960-i) (77+n):Nat) =
      due i n := by
    unfold due prefixV feeV bias biasN
    omega
  have l : ((hint i n+hint i (115+n):Nat):Int)-(2*biasN:Nat) = lowCost i n := by
    unfold lowCost prefixV rightV bias biasN
    omega
  have u : ((hint i n+960000000*hint i 191:Nat):Int)-(biasN+hint i (153+n):Nat) =
      highCost i n := by
    unfold highCost prefixV massV discV Grid.high bias biasN
    omega
  have hl' := checked_good hl
  have hh' := checked_good hh
  rw [l, d] at hl'
  rw [u, d] at hh'
  exact ⟨by omega, hl', hh'⟩

theorem node {i n : Nat} (hi : i ≤ 800) (hn : n < 38) :
    0 ≤ due i n ∧
    Good lowP i (9*i+offset n) (lowCost i n) (due i n) ∧
    Good highP i i (highCost i n) (due i n) := by
  have h := checked (i/9) (by omega)
  have hu := List.all_eq_true.mp h (i%9) (List.mem_range.mpr (by omega))
  have hv := List.all_eq_true.mp hu n (List.mem_range.mpr hn)
  rw [Nat.div_add_mod] at hv
  exact from_test hv

theorem low_limit {i j n m : Nat} (hi : i+j ≤ 800) (hn : n < 38) (hm : m < 38)
    (ha : 18*(((960-(i+j):Nat):Int)+1) > Grid.radius n+Grid.radius m+200) :
    (9*i+offset n)+(9*j+offset m) ≤ lowP.limit := by
  have hs := List.all_eq_true.mp radii n (List.mem_range.mpr hn)
  have hnm := of_decide_eq_true (List.all_eq_true.mp hs m (List.mem_range.mpr hm))
  change (9*i+offset n)+(9*j+offset m) ≤ 8548
  omega

theorem low_total : (lowP.total:Int) = Grid.empty := by decide
theorem high_total : (highP.total:Int) = Grid.high*Grid.total := by decide
theorem threshold_eq : (threshold:Int) = Grid.shortNet+Grid.delta := by decide

#print axioms node
end Middle
