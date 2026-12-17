import EFitLaneLine

/-! Cheap specializations for literal products. No product polynomial
is formed for multiplication by an integer or a decimal literal.
Multiplication by zero discards even a failed right argument. -/
noncomputable section
namespace AppendixE.Lane
open Fit.Code
set_option maxHeartbeats 2850000
set_option maxRecDepth 10000

def Format.timesWhole (F : Format) (c : ℤ) (a : Model) : Model :=
  if c=0 then F.int 0 else if c=1 then a else if c= -1 then a.map Ball.neg else do
    let p ← a
    if |c| *F.size p < cap F.w then some (p.times c) else none

variable {F : Format} {x y s t : ℝ} {a b : Model}
theorem Format.Valid.timesWhole (ha : F.Valid x y a s) (c : ℤ) :
    F.Valid x y (F.timesWhole c a) (c*s) := by
  unfold Format.timesWhole
  split
  next h => simpa [h] using (Format.Valid.int (F:=F) (x:=x) (y:=y) 0)
  split
  next h => simpa [h] using ha
  split
  next h => simpa [h] using ha.neg
  cases a with
  | none => exact fail
  | some p =>
    simp only [Option.bind_eq_bind,Option.bind]
    split
    next hh => exact some.mpr ((some.mp ha).times c hh)
    exact fail

def Format.timesFrac (F : Format) (c : ℤ) (v : ℕ) (a : Model) :=
  F.divide (F.timesWhole c a) v

theorem Format.Valid.timesFrac (ha : F.Valid x y a s) (c : ℤ) (v : ℕ) :
    F.Valid x y (F.timesFrac c v a) ((c:ℝ)/v*s) := by
  rw [div_mul_eq_mul_div]
  exact (ha.timesWhole c).divide _

def Format.timesLit (F : Format) (n : ℕ) (s : Bool) (k : ℕ) (a : Model) :=
  if s then F.timesFrac n (10^k) a else F.timesWhole (↑(n*10^k:ℕ)) a

theorem Format.Valid.timesLit (ha : F.Valid x y a s) (n : ℕ) (z : Bool) (k : ℕ) :
    F.Valid x y (F.timesLit n z k a) ((OfScientific.ofScientific n z k:ℝ)*s) := by
  rw [NNRatCast.ofScientific_eq_ite,Format.timesLit]
  split
  · rw [NNRat.divNat_eq_div]
    push_cast
    simpa only [Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat] using ha.timesFrac n (10^k)
  simpa only [NNRat.cast_natCast,Int.cast_natCast] using ha.timesWhole (↑(n*10^k:ℕ))

def Format.litOrProd (F : Format) (l : Expr) (a b : Model) : Model :=
  match l with
  | .leaf (.nat n) => F.timesWhole n b
  | .leaf (.sci n z k) => F.timesLit n z k b
  | .single .neg (.leaf (.nat n)) => F.timesWhole (-(n:ℤ)) b
  | .single .neg (.leaf (.sci n z k)) => (F.timesLit n z k b).map Ball.neg
  | _ => F.prod a b

theorem Format.Valid.litOrProd {l : Expr}
    (ha : F.Valid x y a (eval x y l)) (hb : F.Valid x y b t) :
    F.Valid x y (F.litOrProd l a b) (eval x y l*t) := by
  unfold Format.litOrProd
  split
  next n => simpa only [eval,Leaf.val,Int.cast_natCast] using hb.timesWhole n
  next n z k => exact hb.timesLit n z k
  next n =>
    simpa only [eval,Leaf.val,Single.val,Int.cast_neg,Int.cast_natCast] using hb.timesWhole (-(n:ℤ))
  next n z k =>
    simpa only [eval,Leaf.val,Single.val,neg_mul] using (hb.timesLit n z k).neg
  exact ha.prod hb

def Format.fastBinary (F : Format) (g : Guides) (h : Special) (f : PairOp)
    (l : Expr) (a b : Node) :=
  match f with
  | .mul => node (F.litOrProd l a.ball b.ball)
  | _ => F.binary g h f a b

theorem Format.fastBinary_valid {H : Special} {A B : Node} {l : Expr}
    (hs : H.Safe F x y) (ha : F.Accept x y A (eval x y l)) (hb : F.Accept x y B t)
    (g : Guides) (f : PairOp) :
    F.Accept x y (F.fastBinary g H f l A B) (f.val (eval x y l) t) := by
  unfold Format.fastBinary
  split
  · exact (ha.1.litOrProd hb.1).packNode
  exact F.binary_valid g hs _ _ _ _ ha _ hb

#print axioms Format.fastBinary_valid
end AppendixE.Lane
