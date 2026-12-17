import MiddleData

namespace Middle
open Packed

def ordered (p : Profile) : Bool := (List.range p.limit).all fun u =>
  Nat.ble (p.bound (u+1)) (p.bound u)

def endpoint (p : Profile) (i q c f d g : Nat) :=
  let other := p.bound (p.limit-q)
  Nat.ble (p.bound q+f) c &&
  Nat.ble (p.total+d+f) (c+g+other) &&
  (Nat.blt 630 i || (Nat.ble (p.cut+f) c &&
    Nat.ble (p.total+threshold+f) (c+max p.cut other)))

def biasN : Nat := 1152921504606846976

def localTest (i n : Nat) :=
  let x := hint i n
  let d := x+hint (960-i) n
  let g := biasN+hint (960-i) (77+n)
  Nat.ble g d &&
  endpoint lowP i (9*i+offset n) (x+hint i (115+n)) (2*biasN) d g &&
  endpoint highP i i (x+960000000*hint i 191) (biasN+hint i (153+n)) d g

def block (b : Nat) := (List.range 9).all fun s =>
  (List.range 38).all fun n => localTest (9*b+s) n

def offsets := (List.range 38).all fun n =>
  (List.range 38).all fun m =>
    decide ((offset n:Int)+offset m+92 ≤
      9*max 160 ((Grid.radius n+Grid.radius m+200)/18))

end Middle
