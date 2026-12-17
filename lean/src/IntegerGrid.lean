import Std

/-! The integer graph from Appendix C, with reflected coordinates for the right
endpoint. The only numerical input to 'make' is the file of integer tables.
The candidate potentials and parent indices are supplied separately. -/
namespace Grid
abbrev Pos := Fin 961
abbrev Mark := Fin 38
abbrev V := Pos × Mark
abbrev Row := Array Int
abbrev Rows := Array Row
def mirror (v : V) : V := (⟨960 - v.1.val, by omega⟩, v.2)
@[simp] theorem mirror_inv (v : V) : mirror (mirror v) = v := by
  ext <;> simp [mirror] <;> omega

def parse (s : String) : Rows :=
  ((s.splitOn "\n").map fun line =>
    ((line.splitOn " ").map fun w => w.toInt?.getD 0).toArray).toArray
@[inline] def readAt (t : Rows) (i j : Nat) : Int := (t[i]?.getD #[])[j]?.getD 0
def low : Int := 680000000
def high : Int := 960000000
def total : Int := 1999871702
def empty : Int := low * total
def delta : Int := (2000000000-total)*20000000 + 100000000000000 + 6250000000000
def globalNet : Int := 666133533718879534
def spanNet : Int := 670407590313799669
def longNet : Int := 669216139592311199
def shortNet : Int := 668136159851715674
def mark (n : Nat) : Int :=
  if n < 25 then n else if n < 37 then 22+4*((n:Int)-25) else 68
def radius (n : Nat) : Int :=
  let j := mark (if n == 24 || n == 37 then n else n+1)
  if n < 25 then min 1800 (max 1524 (1960-30*j)) else 1644-5*j
def mu (t : Rows) (i : Int) := readAt t 0 i.natAbs
def center (i : Nat) : Int := (i:Int) - 480
def massRight (t : Rows) (i : Nat) : Int :=
  ((List.range (3840-4*i)).foldl (fun s (j : Nat) => s+mu t (4*center i+j+1)) 0)
def weight (t : Rows) (i n : Nat) : Int := readAt t (n+1) (center i).natAbs
def charge (t : Rows) (i n : Nat) : Int :=
  let W := weight t i n
  let corr := fun m => (weight t i m - W).natAbs * (mark m-mark n).natAbs * 2500000
  let l := if n == 0 || n == 25 then 0 else corr (n-1)
  let r := if n == 24 || n == 37 then 0 else corr (n+1)
  W * mark n * 10000000 + (max l r : Nat)
def cap (t : Rows) (i n t' : Nat) : Int :=
  let tilt := max (-224) (min 224 (center i))
  min high (if n < 25 then
    mark n * 10000000 + (t':Int)*t'*12500 - readAt t (39+n) (2*(t':Int)+tilt).natAbs
    else readAt t (39+n) t')

structure Arm where
  w : Int
  r : Int
  fee : Int
  wing : Int
  price : Row
  disc : Row
  deriving Inhabited

def arm (t : Rows) (i n : Nat) : Arm := Id.run do
  let mut price := #[cap t i n 0]
  let mut disc : Row := #[0]
  let mut wing : Int := 0
  let mut d : Int := 0
  let r := radius n
  for j in [1:401] do
    let m := mu t (4*center i+j)
    let p := if j ≤ 320 then cap t i n j else high
    if j ≤ 320 then
      price := price.push p
      d := d + (high-p)*m
      disc := disc.push d
    let y := max 0 (2*r-9*(j:Int))
    wing := wing + (low - min p (low + 2000000000*y*y/12960000))*m
  return ⟨weight t i n, r, cap t i n 0 * mu t (4*center i) - charge t i n,
    wing, price, disc⟩

/-- Samples, followed by a cache of prices computed solely from those samples. -/
abbrev Samples := List (Int × Int)
def credit : Samples → Int → Int → Int
  | [], _, _ => 0
  | (u,v)::rest, x, y =>
    let l := x*u
    let r := y*v
    l*r/(l+r) + credit rest x y
def bins : Nat := 256
def ray (j : Nat) : Int × Int :=
  if j ≤ bins then ((j:Int), bins) else ((bins:Int), (2*bins-j:Nat))
def rayValue (s : Samples) (j : Nat) : Int := credit s (ray j).1 (ray j).2
def cache (s : Samples) : Row := Array.ofFn (n := 2*bins+1) (fun j => rayValue s j)
structure Mesh where
  samples : Samples
  values : Row
  safe : Bool
  deriving Inhabited
def table (s : Samples) : Mesh :=
  ⟨s, cache s, s.all fun p => decide (0 < p.1 ∧ 0 < p.2)⟩
def mesh (t : Rows) (k m : Nat) : Mesh :=
  let first := 77 + 65*(k-72)
  table ((List.range 65).map fun q => (readAt t (first+q) (m%2),
    readAt t (first+64-q) (m/2)))
def estimate (z : Mesh) (x y : Int) : Int :=
  let j := if x ≤ y then (((bins:Int)*x)/y).toNat
    else 2*bins - (((bins:Int)*y)/x).toNat - 1
  let (a,b) := ray (j+1)
  let (c,d) := ray j
  let D := a*d-c*b
  if 0 < x ∧ 0 < y ∧ z.safe = true ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      0 < D ∧ 0 ≤ x*d-c*y ∧ 0 ≤ a*y-x*b ∧ j+1 < 2*bins+1 then
    let r := z.values[j+1]?.getD 0
    let t := z.values[j]?.getD 0
    (r*d-t*b)/D*x + (t*a-r*c)/D*y - (z.samples.length : Int)
  else credit z.samples x y

structure Data where
  masses : Row
  arms : Array (Array Arm)
  rates : Array Mesh
def make (t : Rows) : Data :=
  ⟨Array.ofFn (n:=961) (fun i => massRight t i),
   Array.ofFn (n:=961) (fun i => Array.ofFn (n:=38) (fun n => arm t i n)),
   Array.ofFn (n:=352) (fun i => mesh t (72+i.val/4) (i.val%4))⟩
@[inline] def Data.atV (d : Data) (v : V) :=
  ((d.arms[v.1.val]?.getD #[])[v.2.val]?).getD default
@[inline] def Data.mass (d : Data) (v : V) := (d.masses[v.1.val]?).getD 0
def right (d : Data) (v : V) := low*d.mass v - (d.atV v).wing
def fee (d : Data) (v : V) := (d.atV v).fee

def bisect (p q : Row) (w : Nat) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | n+1, l, h =>
    if h ≤ l+1 then l else
    let j := (l+h)/2
    if (p[min j 320]?.getD high) ≤ (q[min (w-j) 320]?.getD high) then
      bisect p q w n j h
    else bisect p q w n l j
def source (x y : Arm) (k : Nat) (mass : Int) : Int :=
  if 18*((k:Int)+1) > x.r+y.r+200 then low*mass-x.wing-y.wing else
  let t := if k ≥ 160 then 320 else bisect x.price y.price (4*k) 10 15 (4*k-15)
  let u := if k ≥ 160 then 320 else min (4*k-t-1) 320
  high*mass-(x.disc[min t 320]?.getD 0)-(y.disc[u]?.getD 0)

def sep (a b : V) := 960-(a.1.val+b.1.val)
def ok (a b : V) : Prop :=
  84 ≤ sep a b ∨ (72 ≤ sep a b ∧ 25 ≤ a.2.val ∧ 25 ≤ b.2.val)
instance (a b : V) : Decidable (ok a b) := by unfold ok; infer_instance
def key (a : V) := 38*a.1.val+a.2.val
def rateIndex (a b : V) := 4*(sep a b-72) + (if a.2.val < 25 then 0 else 1) +
  (if b.2.val < 25 then 0 else 2)
def rates (d : Data) (a b : V) := (d.rates[rateIndex a b]?).getD default
def part (d : Data) (a b : V) :=
  source (d.atV a) (d.atV b) (sep a b) (d.mass a + d.mass b - total)
def raw (d : Data) (a b : V) :=
  if 200 ≤ sep a b then right d a+right d b-empty else
  part d a b + if 160 ≤ sep a b then 0 else
    credit (rates d a b).samples (d.atV a).w (d.atV b).w
def gap (d : Data) (a b : V) :=
  if key a ≤ key b then raw d a b else raw d b a

def tested (a b : V) : Prop := a.1.val ≤ 630 ∧ b.1.val ≤ 480
instance (a b : V) : Decidable (tested a b) := by unfold tested; infer_instance
def passes (a b : V) : Prop :=
  (if a.1.val ≤ 600 then 123 else 117) ≤ sep a b ∧
  sep a b ≤ (if a.1.val ≤ 480 then 137 else if a.1.val ≤ 600 then 143 else 150) ∧
  b.2.val ≤ (if a.1.val ≤ 575 then 24 else if a.1.val ≤ 600 then 25 else 27)
instance (a b : V) : Decidable (passes a b) := by unfold passes; infer_instance
def spacing (a b : V) : Int :=
  if a.1.val ≤ 575 then
    if sep a b ≤ 126 then 167030 else if sep a b = 127 then 166900 else 0
  else if sep a b ≤ 123 then 166934 else if sep a b = 124 then 166850 else 0
def need (a b : V) : Int :=
  if tested a b then
    if 200 ≤ sep a b then longNet+delta
    else if passes a b then spacing a b * 4000000000000 + delta
    else shortNet+delta
  else 0
def pot (p : Rows) (a : V) := readAt p a.1.val a.2.val
def finish (p : Rows) (i : Pos) := readAt p i.val 76
def demand (d : Data) (p : Rows) (a : V) := pot p a + pot p (mirror a) - fee d (mirror a)
def target (d : Data) (p : Rows) (a b : V) :=
  max (max (demand d p a) (demand d p b)) (max (need a b) (need b a))
def fast (d : Data) (p : Rows) (a b : V) : Bool :=
  let z := target d p a b - pot p a - pot p b - part d a b
  if 160 ≤ sep a b then decide (z ≤ 0) else
  let m := rates d a b
  let x := (d.atV a).w
  let y := (d.atV b).w
  decide (z ≤ estimate m x y) || decide (z ≤ credit m.samples x y)
def atPair (d : Data) (p : Rows) (a b : V) : Bool :=
  if key a ≤ key b ∧ ok a b then fast d p a b else true
def labels := List.finRange 38
def positions := List.finRange 961
def cells (d : Data) (p : Rows) (i j : Pos) : Bool :=
  if 960 < i.val+j.val+72 ∨ j.val < i.val then true
  else if i.val+j.val+200 ≤ 960 then
    let z := finish p i + finish p j - empty
    decide ((i.val ≤ 630 ∧ j.val ≤ 480 ∨ j.val ≤ 630 ∧ i.val ≤ 480) → longNet+delta ≤ z)
      && labels.all (fun n => decide (demand d p (i,n) ≤ pot p (i,n) + right d (i,n) + finish p j - empty ∧
          demand d p (j,n) ≤ pot p (j,n) + right d (j,n) + finish p i - empty ∧ 0 ≤ z))
  else labels.all (fun n => labels.all (fun m => atPair d p (i,n) (j,m)))
def parent (p : Rows) (a : V) : Int := readAt p a.1.val (38+a.2.val)
def fromKey (n : Nat) : V := (⟨n/38%961, Nat.mod_lt _ (by decide)⟩,⟨n%38,Nat.mod_lt _ (by decide)⟩)
def single (d : Data) (p : Rows) (a : V) : Bool :=
  let i := fromKey (parent p a).toNat
  let f := pot p a + right d a
  decide (fee d (mirror a) = fee d a ∧
          pot p a ≤ right d (mirror a) + fee d a ∧
          finish p a.1 ≤ f ∧ globalNet+delta ≤ f ∧
          (a.1.val ≤ 630 → spanNet+delta ≤ f)) &&
    (if parent p a < 0 then decide (pot p a = right d (mirror a) + fee d a)
     else decide (ok i (mirror a) ∧ pot p a = pot p i + gap d i (mirror a) + fee d a))

def sweep (d : Data) (p : Rows) : Bool :=
  positions.all fun i => (labels.all fun n => single d p (i,n)) &&
    positions.all fun j => cells d p i j
end Grid
