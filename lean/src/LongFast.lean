import LongCheck
import Hints

namespace LongGrid
open Packed

/-- Cancel the signed offsets before asking the kernel to compare labels. -/
def natCompare (i k : Nat) : Bool :=
  Nat.ble (hint (960-i) k + 1152921504606846976 + 1359912757360000000)
    (hint (960-i) (77+k) + hint i (115+k) + hint (pick (760-i)) 76)

theorem natCompare_ok (i k : Nat) (h : natCompare i k = true) :
    rhs i k ≤ lower endV (760-i) := by
  rw [natCompare, Nat.ble_eq] at h
  unfold lower rhs endV prefixV feeV rightV bias
  rw [show Grid.empty = 1359912757360000000 by decide]
  omega

def fastRow (i : Nat) := floorCheck endV i && scan (natCompare i) 38

theorem correct {n : Nat} (h : scan fastRow n = true) :
    scan (row endV rhs) n = true := by
  rw [scan_ok] at h ⊢
  intro i hi
  have h₁ := h i hi
  rw [fastRow, Bool.and_eq_true] at h₁
  obtain ⟨hf,hc⟩ := h₁
  unfold row
  rw [Bool.and_eq_true, scan_ok]
  exact ⟨hf, fun j hj => decide_eq_true (natCompare_ok i j (scan_ok.mp hc j hj))⟩

def fastChunk (a k : Nat) := scan (fun i => fastRow (a+i)) k

theorem fastExtend {a k : Nat} (ha : scan fastRow a = true) (hk : fastChunk a k = true) :
    scan fastRow (a+k) = true := by
  apply scan_ok.mpr
  intro j hj
  by_cases h : j < a
  · exact scan_ok.mp ha _ h
  · have h' := scan_ok.mp hk (j-a) (by omega)
    rwa [Nat.add_sub_of_le (by omega : a ≤ j)] at h'

end LongGrid

