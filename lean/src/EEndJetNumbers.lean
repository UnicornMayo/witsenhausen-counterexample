import EEndJetExtra

/-! Numeric constants, the interval test for comparisons and the
relative error allowance of the rational tail approximation. -/
namespace AppendixE.End.Table.Jet

def pi0 : Jet := ⟨3141592653589793*10^31,0,0,10^31,true⟩
def phi0 : Jet := ⟨398942280401432*10^31,0,0,10^31,true⟩

def widen (x y : Jet) : Jet :=
  y.grow (y.mag/(10^7)+1) (x.ok && decide (-3*S ≤ x.lo))

def bigger (x y : Jet) : Jet := y.grow 0 (x.check y)

def zone (a b : Int) : Jet :=
  ⟨(a+b)*5*10^39,(b-a)*5*10^39,0,0,true⟩

end AppendixE.End.Table.Jet
