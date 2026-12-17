import ExactGraph
import WordCredit
namespace Packed
open Grid
open SampleNat (strict sum65 fused channel)
def vecSum (k n m x y : Nat) :=
  strict (SampleNat.Rates.left k (channel n)) fun l =>
  strict (SampleNat.Rates.right k (channel m)) fun r =>
  strict x fun a => strict y fun b => sum65 (fused l r a b)

def call (u : Nat) (f : Nat → α) : α := Nat.casesOn (motive:=fun _ => α) u (f 0) fun j => f (Nat.succ j)

def fresh (i n j m k : Nat) : Int :=
  if 200 ≤ k then rightV i n + rightV j m - Grid.empty else
    fastPart i n j m k +
      if 160 ≤ k then 0 else
        (vecSum k n m (weightV i n) (weightV j m) : Int)

def freshRaw (a b : V) :=
  call a.1.val fun i => call a.2.val fun n =>
  call b.1.val fun j => call b.2.val fun m =>
  call (960-(i+j)) fun k => fresh i n j m k

def freshGap (a b : V) :=
  if key a ≤ key b then freshRaw a b else freshRaw b a

def freshTight (a : V) : Bool :=
  let s := parentV a.1.val a.2.val
  let u := fromKey s.toNat
  if s < 0 then decide (prefixV a.1.val a.2.val =
      rightV (mirror a).1.val a.2.val + feeV a.1.val a.2.val)
  else decide (ok u (mirror a) ∧ prefixV a.1.val a.2.val =
      prefixV u.1.val u.2.val + freshGap u (mirror a) + feeV a.1.val a.2.val)

def freshRow (i : Nat) : Bool := labels.all fun n =>
  freshTight (⟨i%961,Nat.mod_lt _ (by decide)⟩,n)
end Packed
