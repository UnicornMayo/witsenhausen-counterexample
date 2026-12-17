import SourceBox

/-! Common integer denominator for the normal primitive and density.
All arithmetic is exact. The integer boxes are scaled by D.
The source variable in G and F is measured in standard deviations. -/
namespace SourceKernel
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def D : Nat := 2000^201 * 2^100 * fact 100 * fact 201
def deg (g : Bool) (i : Nat) : Nat := 2*i + if g then 1 else 0
def den (g : Bool) (i : Nat) : Nat :=
  2000^(deg g i) * 2^i * fact i * if g then 2*i+1 else 1
def coeff (g : Bool) (i : Nat) : Nat := D / den g i

def eval (g : Bool) (x a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => coeff g a + x * eval g x (a+2) n

def fast0 (g : Bool) (x : Nat) : Nat :=
    (coeff g 0 + x *
    (coeff g 2 + x *
    (coeff g 4 + x *
    (coeff g 6 + x *
    (coeff g 8 + x *
    (coeff g 10 + x *
    (coeff g 12 + x *
    (coeff g 14 + x *
    (coeff g 16 + x *
    (coeff g 18 + x *
    (coeff g 20 + x *
    (coeff g 22 + x *
    (coeff g 24 + x *
    (coeff g 26 + x *
    (coeff g 28 + x *
    (coeff g 30 + x *
    (coeff g 32 + x *
    (coeff g 34 + x *
    (coeff g 36 + x *
    (coeff g 38 + x *
    (coeff g 40 + x *
    (coeff g 42 + x *
    (coeff g 44 + x *
    (coeff g 46 + x *
    (coeff g 48 + x *
    (coeff g 50 + x *
    (coeff g 52 + x *
    (coeff g 54 + x *
    (coeff g 56 + x *
    (coeff g 58 + x *
    (coeff g 60 + x *
    (coeff g 62 + x *
    (coeff g 64 + x *
    (coeff g 66 + x *
    (coeff g 68 + x *
    (coeff g 70 + x *
    (coeff g 72 + x *
    (coeff g 74 + x *
    (coeff g 76 + x *
    (coeff g 78 + x *
    (coeff g 80 + x *
    (coeff g 82 + x *
    (coeff g 84 + x *
    (coeff g 86 + x *
    (coeff g 88 + x *
    (coeff g 90 + x *
    (coeff g 92 + x *
    (coeff g 94 + x *
    (coeff g 96 + x *
    (coeff g 98 + x *
    0))))))))))))))))))))))))))))))))))))))))))))))))))

def fast1 (g : Bool) (x : Nat) : Nat :=
    (coeff g 1 + x *
    (coeff g 3 + x *
    (coeff g 5 + x *
    (coeff g 7 + x *
    (coeff g 9 + x *
    (coeff g 11 + x *
    (coeff g 13 + x *
    (coeff g 15 + x *
    (coeff g 17 + x *
    (coeff g 19 + x *
    (coeff g 21 + x *
    (coeff g 23 + x *
    (coeff g 25 + x *
    (coeff g 27 + x *
    (coeff g 29 + x *
    (coeff g 31 + x *
    (coeff g 33 + x *
    (coeff g 35 + x *
    (coeff g 37 + x *
    (coeff g 39 + x *
    (coeff g 41 + x *
    (coeff g 43 + x *
    (coeff g 45 + x *
    (coeff g 47 + x *
    (coeff g 49 + x *
    (coeff g 51 + x *
    (coeff g 53 + x *
    (coeff g 55 + x *
    (coeff g 57 + x *
    (coeff g 59 + x *
    (coeff g 61 + x *
    (coeff g 63 + x *
    (coeff g 65 + x *
    (coeff g 67 + x *
    (coeff g 69 + x *
    (coeff g 71 + x *
    (coeff g 73 + x *
    (coeff g 75 + x *
    (coeff g 77 + x *
    (coeff g 79 + x *
    (coeff g 81 + x *
    (coeff g 83 + x *
    (coeff g 85 + x *
    (coeff g 87 + x *
    (coeff g 89 + x *
    (coeff g 91 + x *
    (coeff g 93 + x *
    (coeff g 95 + x *
    (coeff g 97 + x *
    (coeff g 99 + x *
    0))))))))))))))))))))))))))))))))))))))))))))))))))

def term (g : Bool) (j i : Nat) := j^(deg g i) * coeff g i
def side (g : Bool) (j a : Nat) := j^(deg g a) * eval g (j^4) a 50

structure Box where
  lo : Int
  hi : Int

def short (g : Bool) (j : Nat) : Int :=
  let x := j^4
  (j^(deg g 0) * fast0 g x : Nat) - ((j^(deg g 1) * fast1 g x : Nat) : Int)

theorem short_eq (g : Bool) (j : Nat) :
    short g j = (side g j 0 : Int) - (side g j 1 : Int) := by rfl

def poly (g : Bool) (j : Nat) : Box :=
  let v := short g j
  ⟨v,v+term g j 100⟩

def zero : Box := ⟨0,0⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def sub (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def times (i : Int) (a : Box) : Box :=
  if 0 ≤ i then ⟨i*a.lo,i*a.hi⟩ else ⟨i*a.hi,i*a.lo⟩

def primitive (x : Int) : Box :=
  let b := poly true x.natAbs
  if x < 0 then sub zero b else b
def density (x : Int) : Box := poly false x.natAbs

def half (i b : Int) : Box :=
  let j := 5*i
  let k := j+5*b
  add (times ((1+i*b)*b) (sub (primitive k) (primitive j)))
      (times 400 (sub (density k) (density j)))
def hat (i : Nat) : Box :=
  add (half i (-1)) (if i < 1600 then half i 1 else zero)
def weight (i n : Nat) : Box :=
  sub (primitive (SourceBox.right i n)) (primitive (SourceBox.left i n))

def agrees (b : Box) (v : Nat) : Bool :=
  decide (((v:Int)*2506628274631000503*D ≤ 2000000000000000000000000000*b.lo) ∧
    (2000000000000000000000000000*b.hi < ((v:Int)+1)*2506628274631000502*D))

def every (p : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => p (a+n) && every p a n

def price (get : Nat → Nat → Nat) (row i : Nat) : Bool :=
  if row = 0 then agrees (hat i) (get 0 i)
  else agrees (weight i (row-1)) (get row i)

end SourceKernel
