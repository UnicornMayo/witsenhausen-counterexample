import Packed

/-! Natural-number evaluation of the binary overlap on the 65-point
observation mesh. Both weights may be zero. -/
namespace SampleNat

def channel (n : Nat) : Nat := if n < 25 then 0 else 1

def harmonic (x y : Nat) : Nat := Nat.div (Nat.mul x y) (Nat.add x y)

def term (base l r x y q : Nat) : Nat :=
  harmonic (Nat.mul x (Packed.get (Nat.add base q) l))
    (Nat.mul y (Packed.get (Nat.sub (Nat.add base 64) q) r))

def accum (base l r x y : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => Nat.add (accum base l r x y q) (term base l r x y q)

set_option maxRecDepth 4096 in
def sum65 (f : Nat → Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (f 0)) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6)) (f 7)) (f 8)) (f 9)) (f 10)) (f 11)) (f 12)) (f 13)) (f 14)) (f 15)) (f 16)) (f 17)) (f 18)) (f 19)) (f 20)) (f 21)) (f 22)) (f 23)) (f 24)) (f 25)) (f 26)) (f 27)) (f 28)) (f 29)) (f 30)) (f 31)) (f 32)) (f 33)) (f 34)) (f 35)) (f 36)) (f 37)) (f 38)) (f 39)) (f 40)) (f 41)) (f 42)) (f 43)) (f 44)) (f 45)) (f 46)) (f 47)) (f 48)) (f 49)) (f 50)) (f 51)) (f 52)) (f 53)) (f 54)) (f 55)) (f 56)) (f 57)) (f 58)) (f 59)) (f 60)) (f 61)) (f 62)) (f 63)) (f 64)

def credit (k n m x y : Nat) : Nat :=
  let base := 77+65*(k-72)
  if n < 25 then
    if m < 25 then sum65 (term base 0 0 x y) else sum65 (term base 0 1 x y)
  else
    if m < 25 then sum65 (term base 1 0 x y) else sum65 (term base 1 1 x y)

theorem credit_def (k n m x y : Nat) :
    credit k n m x y = sum65 (term (77+65*(k-72)) (channel n) (channel m) x y) := by
  unfold credit channel
  split <;> split <;> rfl

end SampleNat
