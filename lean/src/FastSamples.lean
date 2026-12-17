import SampleCheck
/-! Integer evaluation of the Gaussian sample floors in Appendix C.
Coordinates k and q encode a spacing between sites of k/20 and an
observation offset (q−32)/12 from the midpoint between the sites. -/
namespace SampleNat
def scale : Nat := 10^54
def splits : Nat := 2^80
def step (v : Nat) := (v*v)/scale
def four (v : Nat) := step (step (step (step v)))
def sixteen (v : Nat) := four (four (four (four v)))
def eighty (v : Nat) := sixteen (sixteen (sixteen (sixteen (sixteen v))))
def lower (p m b : Nat) :=
  eighty (((b*splits + p - m) * scale) / (b*splits))

def sqDiff (a b : Nat) := a*a + b*b - 2*a*b
def w (k : Nat) := (k-1)*80*(k+1)
def r (k : Nat) := max ((k+39)*80*(k+1)) (((k+1)*(k+1)-3200)*(k-1))
def den (k : Nat) := 9216000 * (w k)^2
def damp (k q : Nat) :=
  288*(11*(w k+r k)^2 - 10*(w k)^2) + 55*(sqDiff q 32)*(w k)^2
def tSq (k q : Nat) := 320*(sqDiff (3*k+10*q) 320)*(w k)^2
def num (k : Nat) := 40000000000000*k*k
def divisor : Nat := 400*20001*12
def piLo : Nat := 2506628274631000502
def piHi : Nat := 2506628274631000503
def base : Nat := 1000000000000000000

def test (p d u v m n a b : Nat) : Bool :=
  decide (0 < a) && decide (0 < b) && decide (0 < u) && decide (0 < v) &&
  decide (a*scale*(u+v)*piHi*d ≤ p*u*v*base) &&
  decide (p*scale*base < (a+1)*(m+n)*piLo*d) &&
  decide (b*scale*piHi*d ≤ p*u*base) &&
  decide (p*scale*base < (b+1)*m*piLo*d)

def row (k q a b : Nat) :=
  let h := den k
  let α := damp k q
  let y := tSq k q
  let x := α+y
  let z := α+5*h
  test (num k) divisor (lower 0 x h) (lower y z h)
    (lower x 0 h) (lower z y h) a b

def block (get : Nat → Nat → Nat) (i : Nat) :=
  (List.range 65).all fun q =>
    row (i+72) q (get (77+65*i+q) 0) (get (77+65*i+q) 1)
end SampleNat
