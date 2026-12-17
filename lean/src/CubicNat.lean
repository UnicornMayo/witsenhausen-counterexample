import CubicCheck

/-! Natural-number inequalities for the two families of cubic local cost bounds. -/
namespace CubicKernel

def scan (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && scan f n

theorem scan_ok {f : Nat → Bool} {n : Nat} (h : scan f n = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    intro j hj
    by_cases h' : j = n
    · exact h' ▸ h.1
    · exact ih h.2 j (by omega)

/-- The cubic has coefficients p, -q, r on the interval ending at a/b.
The proposed upper bound on 2000000000 times this cubic is c.
The rational switching point is d/e. The two natural differences in the
stationary branch are used only after checking that their signs are valid. -/
def test (p q r a b c : Nat) : Bool :=
  let N := 2000000000
  let d := min (2*r*a) (q*b-r*a)
  let e := 2*r*b
  let D := q^2-3*r*p
  let L := c*(27*r^2)+N*3*q*D
  let R := N*q^3
  Nat.ble 1 r && Nat.ble 1 b && Nat.ble (r*a) (q*b) &&
    ((Nat.ble (2*q*d*e) (p*e^2+3*r*d^2) &&
        Nat.ble (N*(p*a*b^2+r*a^3)) (c*b^3+N*q*a^2*b)) ||
     (Nat.ble (p*e^2+3*r*d^2) (2*q*d*e) &&
      Nat.ble (3*r*p) (q^2) && Nat.ble R L && Nat.ble (4*N^2*D^3) ((L-R)^2)))

def first (n j w : Nat) : Bool :=
  test j (2078+57*n) (1040+160*n) 23 50 (2000*w)

def risk (s : Nat) := if s < 12 then 22+4*s else 68

def second (s j w : Nat) : Bool :=
  let m := risk s
  let r := 1031 - 15*m
  let a := m*10000000 + j^2*12500
  Nat.ble (15*m) 1031 && Nat.ble w (j^2*12500+620000000) && Nat.ble w a &&
    test (6*j) (240+3*r) r 9 5 (6000*(a-w))

def typeOne (get : Nat → Nat → Nat) (n : Nat) : Bool :=
  scan (fun j => first n j (get (39+n) j)) 865

def typeTwo (get : Nat → Nat → Nat) (s : Nat) : Bool :=
  scan (fun j => second s j (get (39+(25+s)) j)) 321

end CubicKernel

