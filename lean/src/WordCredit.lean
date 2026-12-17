import WordRates

namespace SampleNat

/-- Evaluating the scrutinee first exposes the numeral to the kernel's
cache even when it was supplied as a compound expression. -/
def strict (u : Nat) (f : Nat → Nat) : Nat := Nat.casesOn (motive := fun _ => Nat) u (f 0) (fun j => f (Nat.succ j))

theorem strict_eq (u : Nat) (f : Nat → Nat) : strict u f = f u := by cases u <;> rfl

def fused (l r x y q : Nat) :=
  harmonic (Nat.mul x (Rates.lane l q)) (Nat.mul y (Rates.lane r q))

def fusedCredit (k n m x y : Nat) :=
  sum65 (fused (Rates.left k (channel n)) (Rates.right k (channel m)) x y)

def wordCredit (k n m x y : Nat) :=
  strict k fun j =>
  strict (channel n) fun l =>
  strict (channel m) fun r =>
  strict x fun a =>
  strict y fun b =>
  sum65 (fused (Rates.left j l) (Rates.right j r) a b)

def forcedCredit (k n m x y : Nat) :=
  strict k fun j =>
  strict x fun a =>
  strict y fun b =>
  credit j n m a b

end SampleNat
