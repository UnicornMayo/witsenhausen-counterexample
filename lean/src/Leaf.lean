import Branches
import Domains
import Planes
import Low
namespace Forest
def Box.c (B : Box) := max ((961-B.y)/2) (960-B.b-B.y)
def Box.d (B : Box) := 960-B.a-B.x
def lane (w i : Nat) := Nat.land (Nat.shiftRight w (Nat.mul 64 i)) 0xffffffffffffffff
def amount (w i : Nat) : Int := Int.ofNat (lane w i) - 1152921504606846976
structure Terms where
  q1 : Int
  q2 : Int
  q3 : Int
  L1 : Int
  L2 : Int
  L3 : Int
  R1 : Int
  R2 : Int
  R3 : Int

def terms (w : Nat) : Terms :=
  ⟨amount w 0, amount w 1, amount w 2, amount w 3, amount w 4, amount w 5,
    amount w 6, amount w 7, amount w 8⟩

structure Plane where
  h : Nat
  low : Nat
  start : Nat
  α : Int
  β : Int
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat
  req : Nat
  t : Terms

def plane (w : Nat) : Plane :=
  ⟨Nat.land (lane w 9) 31, Nat.land (Nat.shiftRight (lane w 9) 5) 127,
   Nat.shiftRight (lane w 9) 12, Int.ofNat (lane w 10), Int.ofNat (lane w 11),
   Nat.land (lane w 12) 0xffffffff,Nat.shiftRight (lane w 12) 32,
   Nat.land (lane w 13) 0xffffffff,Nat.shiftRight (lane w 13) 32,
   lane w 14, terms w⟩

def onLeaf (test : Box → Plane → Bool) (i : Nat) : Bool :=
  call (Domains i) fun w => call (Planes i) fun v => test (decode w) (plane v)
theorem onLeaf_eq (test : Box → Plane → Bool) (i : Nat) :
    onLeaf test i = test (decode (Domains i)) (plane (Planes i)) := by simp [onLeaf,call_eq]
end Forest
