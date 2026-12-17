import SampleCheck
namespace SourceBox
open BinaryBox

structure Box where
  lo : Rat
  hi : Rat
  deriving Inhabited

def zero : Box := ⟨0,0⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def sub (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def times (r : Int) (x : Box) : Box :=
  if 0 ≤ r then ⟨r*x.lo,r*x.hi⟩ else ⟨r*x.hi,r*x.lo⟩

def factorial : Nat → Nat
  | 0 => 1
  | i+1 => (i+1)*factorial i

/-- One rounded-down signed Taylor term for the unnormalized normal primitive. -/
def term (j i : Nat) : Int :=
  ((-1:Int)^i*M*((j:Int)^(2*i+1))) /
    ((2000:Int)^(2*i+1)*2^i*(factorial i:Int)*(2*(i:Int)+1))

def accum (j : Nat) : Nat → Int
  | 0 => 0
  | n+1 => accum j n + term j n

def one (j : Nat) : Box :=
  let v := accum j 100
  ⟨(v:Rat)/R, ((v+term j 100+101:Int):Rat)/R⟩

def cache (f : Nat → Box) : Array Box := Array.ofFn (n:=11013) fun j => f j
def fetch (t : Array Box) (f : Nat → Box) (j : Nat) :=
  if h : j < t.size then t[j] else f j

def primitive (t : Array Box) (x : Int) :=
  let b := fetch t one x.natAbs
  if x < 0 then sub zero b else b

def value (j : Nat) : Box :=
  let a : Rat := ((j:Rat)/2000)^2/2
  ⟨lower (-a),if 0 < lower a then 1/lower a else 1⟩

def pdf (u : Array Box) (x : Int) := fetch u value x.natAbs

def hatHalf (t u : Array Box) (i b : Int) : Box :=
  let j := 5*i
  let k := j+5*b
  add (times ((1+i*b)*b) (sub (primitive t k) (primitive t j)))
      (times 400 (sub (pdf u k) (pdf u j)))
def hat (t u : Array Box) (i : Nat) : Box :=
  add (hatHalf t u i (-1)) (if i < 1600 then hatHalf t u i 1 else zero)
def left (i n : Nat) : Int := 20*(i:Int) - 2*((if n < 25 then 706 else 560) - 7*Grid.mark n)
def right (i n : Nat) : Int := 20*(i:Int) + 2*((if n < 25 then 706 else 560) - 7*Grid.mark n)
def weight (t : Array Box) (i n : Nat) :=
  sub (primitive t (right i n)) (primitive t (left i n))

def agrees (b : Box) (v : Int) : Bool :=
  decide (0 ≤ v ∧ (v:Rat)*qHi ≤ 2000000000*b.lo ∧ 2000000000*b.hi < ((v:Rat)+1)*qLo)
def verify (data : Grid.Rows) : Bool :=
  let t := cache one
  let u := cache value
  (List.range 1601).all (fun i => agrees (hat t u i) (Grid.readAt data 0 i)) &&
    (List.range 38).all (fun n => (List.range 481).all (fun i =>
      agrees (weight t i n) (Grid.readAt data (n+1) i)))
end SourceBox
