import Init
/-! Second-order interval arithmetic on a common variable in [-1,1].
All four components are signed fixed-point integers. -/
namespace AppendixE.End.Table
set_option maxRecDepth 12000

def S : Int := 10^46
def ab (n : Int) : Int := n.natAbs

structure Jet where
  a : Int
  b : Int
  c : Int
  e : Int
  ok : Bool
deriving Repr

namespace Jet

def unit (x : Int) : Jet := ⟨x*S,0,0,0,true⟩
def const (x : Int) : Jet := ⟨x,0,0,0,true⟩
def mid (x : Jet) : Jet := ⟨x.a,x.b,x.c,0,true⟩
def dev (x : Jet) : Int := ab x.b+ab x.c+x.e
def mag (x : Jet) : Int := ab x.a+x.dev
def lo (x : Jet) : Int := x.a-x.dev
def hi (x : Jet) : Int := x.a+x.dev
def add (x y : Jet) : Jet := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.e+y.e,x.ok && y.ok⟩
def sub (x y : Jet) : Jet := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.e+y.e,x.ok && y.ok⟩
def grow (x : Jet) (u : Int) (valid : Bool) : Jet := ⟨x.a,x.b,x.c,x.e+u,x.ok && valid⟩
def prodErr (x y : Jet) := x.mag*y.e+(ab y.a+ab y.b+ab y.c)*x.e+
  ab (x.b*y.c+x.c*y.b)+ab (x.c*y.c)

def mul (x y : Jet) : Jet :=
  ⟨x.a*y.a/S,(x.a*y.b+x.b*y.a)/S,(x.a*y.c+x.b*y.b+x.c*y.a)/S,
   prodErr x y/S+4,x.ok && y.ok⟩

def div (x y : Jet) : Jet :=
  let a := x.a*S/y.a
  let b := (x.b*S-y.b*a)/y.a
  let c := (x.c*S-y.c*a-y.b*b)/y.a
  let f : Jet := ⟨a,b,c,0,true⟩
  ⟨a,b,c,((x.sub (f.mul y)).mag*S)/y.lo+1,x.ok && y.ok && decide (0 < y.lo)⟩
end Jet
end AppendixE.End.Table
