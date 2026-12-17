import ProjectBank
import ProjectSites

/-!
# All labels of one endpoint in parallel

Each word has 38 lanes, one per label. The high bit of each 64-bit
lane is a comparison flag. Only flags in the requested interval matter.
-/
namespace Project

def bankSize : Nat := Nat.shiftLeft 1 2432
def unit38 : Nat := Nat.div (Nat.sub bankSize 1) 18446744073709551615
def copies (x : Nat) := Nat.mul unit38 x
def flag : Nat := copies 9223372036854775808

def mask (n0 n1 : Nat) :=
  Nat.shiftLeft (Nat.mod flag (Nat.shiftLeft 1 (Nat.mul 64 (n1+1-n0)))) (Nat.mul 64 n0)

def minus (x y : Nat) := Nat.sub (Nat.add x flag) (Nat.mod y bankSize)

def rowMask (w d z α x0 x1 U V : Nat) :=
  let credit := Nat.add z (Nat.mul w α)
  Nat.land (minus w (copies x0)) (Nat.land (minus (copies x1) w)
    (Nat.land (minus z unit38) (Nat.land (minus credit (copies U))
      (minus credit (Nat.add d (copies V))))))

def intercept (L q : Int) (i : Nat) := (L+1152921504606846976-q*i).toNat

def rowCheck (n0 n1 h x0 x1 A : Nat) (q1 q2 q3 L1 L2 L3 : Int) (i : Nat) :=
  let U := max (intercept L1 q1 i) (intercept L3 q3 i)
  let V := intercept L2 q2 i
  let M := mask n0 n1
  Nat.ble U 4611686018427387903 &&
  Nat.ble V 4611686018427387903 &&
  Nat.beq (Nat.land (rowMask (weights i) (demands i) (cache i h) A x0 x1 U V) M) M

def endpoint (a b n0 n1 h x0 x1 : Nat) (α q1 q2 q3 L1 L2 L3 : Int) :=
  Nat.ble b 960 && Nat.ble n1 37 && Nat.ble h 27 &&
  Nat.ble x0 1073741823 && Nat.ble x1 1073741823 &&
  decide (0 ≤ α) && Nat.ble α.toNat 5368709120 &&
  LongGrid.scan (fun t => rowCheck n0 n1 h x0 x1 α.toNat q1 q2 q3 L1 L2 L3 (a+t)) (b+1-a)

end Project
