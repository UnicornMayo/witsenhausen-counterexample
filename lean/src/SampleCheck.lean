import IntegerGrid

namespace BinaryBox
/-- Repeated squaring after scaling down by 2^80. Each square is
rounded toward zero at a fixed scale, with nonnegative input. -/
def M : Int := 10^54
def R : Rat := (M : Rat)
def grow (i : Int) : Nat → Int
  | 0 => i
  | n+1 => let v := grow i n; v*v/M
def lower (x : Rat) : Rat :=
  (grow (max 0 (((x/2^80 + 1)*R).floor)) 80 : Rat) / R
def qLo : Rat := 2506628274631000502/1000000000000000000
def qHi : Rat := 2506628274631000503/1000000000000000000
def slope (d : Rat) := max (1+2/d) (d/4-2/d)
def damp (d y : Rat) :=
  let s := max (slope (d-1/20)) (slope (d+1/20))
  (11*(1+s)^2-10)/32000 + 11/12800*y^2
def num (d : Rat) := 20000*2000000000*d^2/(20001*12)
def check (a : Bool) (d y : Rat) (v : Int) : Bool :=
  let x := damp d y + (d/2+y)^2/2
  let z := damp d y + 5 - (d/2+y)^2/2
  let u := lower (-x)
  let w := lower (-z)
  let hi := 1/u + if a then 1/w else 0
  let lo := lower x + if a then lower z else 0
  decide (0 < v ∧ 0 < u ∧ 0 < w ∧
    (v:Rat)*hi*qHi ≤ num d ∧ num d < ((v:Rat)+1)*lo*qLo)
def audit (t : Grid.Rows) : Bool :=
  (List.range 88).all fun i => (List.range 2).all fun j =>
    (List.range 65).all fun q =>
      check (decide (j = 0)) (((i:Rat)+72)/20) (((q:Rat)-32)/12)
        (Grid.readAt t (77+65*i+q) j)
end BinaryBox
