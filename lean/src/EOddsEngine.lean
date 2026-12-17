import EOddsInterval

/-! Interval image of one oriented side. Endpoints in this evaluator
are integers in units of 10⁻¹². The notation c n and bin m n uses
millionths solely for convenient small constants. -/
namespace AppendixE.Odds.Intv
open R
set_option maxHeartbeats 2200000
structure Params where
  outer : R
  shared : R
  a : ℤ
  β : ℤ
  e : ℤ
  g : ℤ
  f : ℤ
  h : ℤ
  K : ℤ
  Γ : ℤ
  G : ℤ
  deriving Repr

def U := bin 0 5910
def unitR := bin 0 1000000
def N₁ := bin (-100000) 100000
def N₂ := bin 0 10000
def k := bin 0 36000
def nom := bin 0 480000

namespace Params
variable (b : Params)
def B : R := ⟨0,b.β⟩
def E : R := ⟨0,b.e⟩
def J : R := ⟨-D,b.g⟩
def F : R := ⟨0,b.f⟩
def H : R := ⟨0,b.h⟩
def K₀ : R := ⟨0,b.K⟩
def Γ₀ : R := ⟨0,b.Γ⟩
def G₀ : R := ⟨0,b.G⟩
def I : R := ⟨b.outer.lo,b.shared.hi⟩
def X : R := ⟨min 0 (D-5*b.a),1850000000000⟩
def Y : R := ⟨min 0 (D-(15*b.a+1)/2),1905000000000⟩
def W : R := ⟨min (-590000000000) (point b.a*(c 1000000-c 2500000*point b.a)).lo,100000000000⟩

def slope (v : R) := c 2000000*b.W*v + b.B*b.Y*(c 3000000*v.square-U)
  - c 2000000*b.B*U - c 8000000*b.Γ₀*(v.square*v)
  - c 22500000*b.B.square*v*(v.square-U)
def nominal (v bt : R) :=
  let w := c (-1640000)*U
  (c 2000000*w*v+c 3000000*bt*(v.square-U))*(c 1000000-c 4000000*w-c 12000000*bt*v)
def outerD := c 65000 - c 36000*b.slope b.outer + k*nominal b.outer nom
def middleD := c 36000*b.slope b.shared + k*nominal b.shared (-nom)
def T₄ := N₂*b.I.square
def Q₂ := b.T₄+U.square
def P := c 2000000*b.E+c 3000000*b.J*b.I
def V := c 625000*b.K₀*(c 100000*b.P.abs+c 3000000*U*b.J.abs).square
def T (r s : R) := b.Y*s - c 7500000*b.B*r
def mean (r s : R) :=
  (b.X*r+b.T r s*b.I)*N₂-(b.T r s+c 2000000*s)*U*N₁-c 11250000*b.B*s*b.Q₂
def pointH (t : R) :=
  let q := t.square-U
  b.X*b.E*t.square + b.T b.E b.J*t*q - c 2000000*b.J*U*t - c 11250000*b.B*b.J*q.square
def own (t : R) :=
  b.pointH t - b.mean (b.E-c 500000*b.F) (b.J-c 500000*b.H) + b.V +
    b.G₀*b.T₄ - b.G₀*t.square.square
def other := c 500000*b.mean b.F b.H+b.V
def disp (o : Params) (t : R) := c 225000*unitR+c 800000*(unitR+b.own t+o.other)

end Params
structure Summary where
  left : ℤ
  middle : ℤ
  right : ℤ
  p : ℤ
  x : ℤ
  y : ℤ
  s : ℤ
  deriving Repr

def summary (a b : Params) (w : ℤ) : Summary :=
  ⟨a.outerD.lo,w+a.middleD.lo+b.middleD.lo,b.outerD.lo,
    (a.disp b a.outer).abs.hi,(a.disp b a.shared).abs.hi,
    (b.disp a b.shared).abs.hi,(b.disp a b.outer).abs.hi⟩

def Summary.fits (m n : Summary) : Bool :=
  decide (n.left ≤ m.left ∧ n.middle ≤ m.middle ∧ n.right ≤ m.right ∧ m.p ≤ n.p ∧
    m.x ≤ n.x ∧ m.y ≤ n.y ∧ m.s ≤ n.s)

end AppendixE.Odds.Intv
