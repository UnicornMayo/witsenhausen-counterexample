import WingPacked

namespace Packed
open Grid PackedNat

def siteTest (i n : Nat) : Bool :=
  decide (feeV i n = feeFast i n ∧
    weightV i n = wNat i n ∧
    rightV i n = rightFast i n ∧
    discV i n = (weighted i (discounts i n):Int) ∧
    feeV (960-i) n = feeV i n ∧
    prefixV i n ≤ rightV (960-i) n + feeV i n ∧
    endV i ≤ prefixV i n + rightV i n ∧
    globalNet + delta ≤ prefixV i n + rightV i n ∧
    (i ≤ 630 → spanNet + delta ≤ prefixV i n + rightV i n))

def vertexRow (i : Nat) : Bool :=
  decide (hitV i < 38 ∧ endV i = prefixV i (hitV i) + rightV i (hitV i)) &&
    (List.range 38).all (siteTest i)
def block (f : Nat → Bool) (i n : Nat) :=
  (List.range' i n).all f
end Packed
