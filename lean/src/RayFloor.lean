import RayData

/-! Certificate hints for the harmonic overlap. Zero requests the
trivial bound. One requests the original 65-term integer sum. A larger
value encodes the index of a proposed adjacent pair of chart entries
plus two. Invalid interpolation hints return the trivial bound. -/
namespace RayFloor
open Hint SampleNat

def S : Nat := 1048576
def label (l : Nat) : Nat := Nat.mul 25 l
def exactCost (k l r x y : Nat) :=
  wordCredit k (label l) (label r) x y
def code (k l r : Nat) := 4*k+2*l+r

def mix (x y L R a b : Nat) : Nat :=
  ((x*R-S*y)*a + (S*y-L*x)*b) / (S*(R-L))

def admissible (k l r x y i : Nat) :=
  Nat.blt (i+1) count &&
  Nat.beq (tag i) (code k l r) &&
  Nat.beq (tag (i+1)) (code k l r) &&
  Nat.blt (arg i) (arg (i+1)) &&
  Nat.ble (S*y) (x*arg (i+1)) && Nat.ble (arg i*x) (S*y)

def chart (k l r x y i : Nat) : Nat :=
  if admissible k l r x y i then
    mix x y (arg i) (arg (i+1)) (val i) (val (i+1))
  else 0

def reverseOrder (l r x y : Nat) :=
  Nat.blt y x || (Nat.beq x y && Nat.blt r l)

def lowerNat (k l r x y branch : Nat) : Nat :=
  if Nat.beq branch 0 then 0
  else if Nat.beq branch 1 then exactCost k l r x y
  else if reverseOrder l r x y then chart k r l y x (branch-2)
  else chart k l r x y (branch-2)

def lower (k l r x y branch : Nat) : Int := (lowerNat k l r x y branch:Int)

end RayFloor
