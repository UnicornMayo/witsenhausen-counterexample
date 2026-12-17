import Leaf
import Hints4
import ProjectLocal
import RayFloor
namespace Forest
open Project SampleNat RayFloor

def offset (P : Plane) (k h : Nat) (t : Terms) : Int :=
  level h * Grid.total +
    max (t.q1*(960-(k:Int))-t.L1-t.R1)
      (max (t.q2*(960-(k:Int))-t.L2-t.R2)
        ((P.req:Int)+t.q3*(960-(k:Int))-t.L3-t.R3))

def branch (w n : Nat) := Nat.land (Nat.shiftRight w (Nat.mul n 13)) 8191

def testFour (B : Box) (P : Plane) (k w : Nat) (z : Int) : Bool :=
  let l := channel B.l
  let r := channel B.r
  decide (P.α*P.x0+P.β*P.y0+z ≤ lower k l r P.x0 P.y0 (branch w 0)) &&
  decide (P.α*P.x0+P.β*P.y1+z ≤ lower k l r P.x0 P.y1 (branch w 1)) &&
  decide (P.α*P.x1+P.β*P.y0+z ≤ lower k l r P.x1 P.y0 (branch w 2)) &&
  decide (P.α*P.x1+P.β*P.y1+z ≤ lower k l r P.x1 P.y1 (branch w 3))

def checkFour (B : Box) (P : Plane) (k : Nat) : Bool :=
  call (Hints4 (P.start+(k-B.x))) fun w =>
    testFour B P k w (offset P k P.h P.t+65) &&
    (Nat.beq P.low 0 || testFour B P k w (offset P k 0 (terms (Low P.low))+65))

def checkPlane (B : Box) (P : Plane) : Bool :=
  rangeCheck (checkFour B P) B.x (B.y+1-B.x)
end Forest
