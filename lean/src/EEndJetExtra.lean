import EEndJet
import Mathlib.Data.Nat.Sqrt

/-! Nonlinear jet operations. Logarithms, square roots and implicit
spacings are checked by residuals, so only exponential evaluation uses
a predetermined approximation formula. -/
namespace AppendixE.End.Table
set_option maxRecDepth 12000

structure Guess where
  a : Int
  b : Int
  c : Int
deriving Repr

def Guess.jet (g : Guess) : Jet := ⟨g.a,g.b,g.c,0,true⟩

namespace Jet
def sq (x : Jet) := x.mul x
def cube (x : Jet) := x.sq.mul x
def pow4 (x : Jet) := x.sq.sq
def sqpow (x : Jet) : Nat → Jet
| 0 => x
| n+1 => (sqpow x n).sq

def approxExp (x : Jet) := ((unit 1).add (x.div (unit (2^64)))).sqpow 64
def exp (x : Jet) :=
  let e := x.approxExp
  e.grow (e.mag/(10^14)+1) (x.ok && decide (x.mag ≤ 100*S))

def byResidual (target model center : Jet) (lower : Int) : Jet :=
  let residual := target.sub model
  center.grow (residual.mag*S/lower+1) (residual.ok && decide (0 < lower))

def log (x : Jet) (g : Guess) :=
  let y := g.jet
  byResidual x y.exp y (min x.lo y.exp.lo)

def rootModel (x : Jet) : Guess :=
  let a : Int := Nat.sqrt (x.a*S).toNat
  let b := x.b*S/(2*a)
  let c := (x.c*S-b*b)/(2*a)
  ⟨a,b,c⟩

def sqrt (x : Jet) :=
  let y := x.rootModel.jet
  (byResidual x y.sq y y.lo).grow 0 (decide (0 ≤ x.lo))

def decimal (x : Int) := const (x*10^38)
def radius (x : Jet) :=
  (decimal 224400000).add
    (((unit 1).add (((x.add (decimal 680000000)).mul (decimal 500000000)).div
      (decimal 10600000000)).sq).sqrt)

def neg (x : Jet) := (unit 0).sub x
def left (x : Jet) := x.sub x.neg.radius
def right (x : Jet) := x.add x.radius

def next (x : Jet) (g : Guess) :=
  let n := g.jet
  byResidual x.right n.left n (95*10^44)

def absOk (x : Jet) : Bool := x.ok && decide (0 ≤ x.lo)
def check (x y : Jet) := (y.sub x).absOk

end Jet
end AppendixE.End.Table
