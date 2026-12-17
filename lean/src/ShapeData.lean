import Packed
namespace Packed
set_option maxHeartbeats 0
set_option maxRecDepth 12000
def amount (j : Nat) := get 0 (Int.natAbs ((j:Int) - 1920))
def massAll := ((List.range 3841).map amount).sum

theorem massOK : massAll = 1999871702 := by decide +kernel

def gain (n z : Nat) := get (39+n) z

/-- The clipped inward shift disappears from the tests. A risk label
needs just one check per absolute index of the cubic correction. -/
def checkA (n z : Nat) : Bool :=
  let g := gain n z
  let m := (z-224)/2
  decide (g ≤ 200000000 ∧ g ≤ 20000000 + 12500*(m*m) ∧
    (z < 863 → g ≤ gain n (z+2) ∧
      gain n (z+2) ≤ g + (if z ≤ 304 then 387500 else 1000000)))

def checkC (n j : Nat) : Bool :=
  let v := gain n j
  decide ((j ≤ 15 → v ≤ 640000000) ∧
          (269 ≤ j → 640000000 ≤ v) ∧
          (280 ≤ j → 680000000 ≤ v) ∧
          (15 ≤ j → j < 320 → v ≤ gain n (j+1)) ∧
          (j = 320 → 960000000 ≤ v))

def testA (n : Nat) : Bool := (List.range 865).all (checkA n)
def testC (n : Nat) : Bool := (List.range 321).all (checkC (25+n))
theorem testC_ok : (List.range 13).all testC = true := by decide +kernel
theorem testA0 : testA 0 = true := by decide +kernel
theorem testA1 : testA 1 = true := by decide +kernel
theorem testA2 : testA 2 = true := by decide +kernel
theorem testA3 : testA 3 = true := by decide +kernel
theorem testA4 : testA 4 = true := by decide +kernel
theorem testA5 : testA 5 = true := by decide +kernel
theorem testA6 : testA 6 = true := by decide +kernel
theorem testA7 : testA 7 = true := by decide +kernel
theorem testA8 : testA 8 = true := by decide +kernel
theorem testA9 : testA 9 = true := by decide +kernel
theorem testA10 : testA 10 = true := by decide +kernel
theorem testA11 : testA 11 = true := by decide +kernel
theorem testA12 : testA 12 = true := by decide +kernel
theorem testA13 : testA 13 = true := by decide +kernel
theorem testA14 : testA 14 = true := by decide +kernel
theorem testA15 : testA 15 = true := by decide +kernel
theorem testA16 : testA 16 = true := by decide +kernel
theorem testA17 : testA 17 = true := by decide +kernel
theorem testA18 : testA 18 = true := by decide +kernel
theorem testA19 : testA 19 = true := by decide +kernel
theorem testA20 : testA 20 = true := by decide +kernel
theorem testA21 : testA 21 = true := by decide +kernel
theorem testA22 : testA 22 = true := by decide +kernel
theorem testA23 : testA 23 = true := by decide +kernel
theorem testA24 : testA 24 = true := by decide +kernel
end Packed
