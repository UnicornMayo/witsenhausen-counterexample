import ELaneMoment
import EFitLaneExp

/-! Complete packed implementation of the oriented Gaussian integral,
with the density ratio evaluated once before the finite binomial sum. -/
noncomputable section
namespace AppendixE.Lane
open Series
set_option maxHeartbeats 3000000

def Format.change (F : Format) (a b : Model) (i k : ℕ) :=
  F.expTaylor (F.divide (F.prod (F.sub a b) (F.plus a b)) 50) i k

def Format.accumulate (F : Format) (v : ℕ → Model) : ℕ → Model
  | 0 => F.int 0
  | n+1 => F.plus (F.accumulate v n) (v n)

def Format.moment (F : Format) (a b c : Model) (j i k : ℕ) :=
  let r := F.change a b i k
  let shift := F.sub b a
  F.accumulate (fun l =>
    F.prod (F.prod (F.int (j.choose l)) (F.block b c r l)) (F.power shift (j-l))) (j+1)

variable {F : Format} {x y z w d : ℝ} {a b c : Model}

theorem Format.Valid.change (ha : F.Valid x y a z) (hb : F.Valid x y b w) (i k : ℕ) :
    F.Valid x y (F.change a b i k) (Real.exp ((z^2-w^2)/50)) := by
  have h := (((ha.sub hb).prod (ha.plus hb)).divide 50).expTaylor i k
  rw [show (z-w)*(z+w)=z^2-w^2 by ring] at h
  simpa only [Nat.cast_ofNat,Format.change] using h

theorem Format.Valid.accumulate {v : ℕ → Model} {f : ℕ → ℝ}
    (hv : ∀ i, F.Valid x y (v i) (f i)) (n : ℕ) :
    F.Valid x y (F.accumulate v n) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero =>
    rw [Format.accumulate,Finset.range_zero,Finset.sum_empty]
    simpa only [Int.cast_zero] using (Format.Valid.int (F:=F) (x:=x) (y:=y) 0)
  | succ n ih =>
    rw [Format.accumulate,Finset.sum_range_succ]
    exact ih.plus (hv n)

theorem Format.Valid.moment (ha : F.Valid x y a z) (hb : F.Valid x y b w)
    (hc : F.Valid x y c d) (j i k : ℕ) :
    F.Valid x y (F.moment a b c j i k) (Series.moments z w d j) := by
  rw [Series.assemble,Series.shift,one_pow,mul_one,neg_sub]
  unfold Format.moment
  refine Format.Valid.accumulate (fun l => ?_) _
  exact ((Format.Valid.nat _).prod (hb.block hc (ha.change hb i k) l)).prod
    ((hb.sub ha).power _)

#print axioms Format.Valid.moment
end AppendixE.Lane
