import ELaneIntegral

/-! Normalized Gaussian moments and the finite change of origin,
including signed widths. All operations have optional failure. -/
noncomputable section
namespace AppendixE.Lane
open Series
set_option maxHeartbeats 2300000

def Format.pow (F : Format) (a : Model) : ℕ → Model
  | 0 => F.int 1
  | n+1 => F.prod (F.pow a n) a

def Format.az (F : Format) (w d : Model) :=
  F.divide (F.prod (w.map Ball.neg) d) 25

def Format.factor (F : Format) (w d : Model) (k : ℕ) :=
  F.integral (F.az w d) (F.az d d) k

def Format.core (F : Format) (w d : Model) (k : ℕ) :=
  F.prod (F.pow d (k+1)) (F.factor w d k)

def Format.block (F : Format) (w d r : Model) (k : ℕ) :=
  F.prod r (F.core w d k)

variable {F : Format} {x y z w d : ℝ} {a b c : Model}

theorem Format.Valid.pow (ha : F.Valid x y a d) (k : ℕ) :
    F.Valid x y (F.pow a k) (d^k) := by
  induction k with
  | zero =>
    rw [Format.pow,pow_zero]
    simpa only [Int.cast_one] using (Format.Valid.int (F:=F) (x:=x) (y:=y) 1)
  | succ k ih => rw [Format.pow,pow_succ];exact ih.prod ha

theorem Format.Valid.az (ha : F.Valid x y a w) (hb : F.Valid x y b d) :
    F.Valid x y (F.az a b) (Series.lin w d) := by
  simpa only [Nat.cast_ofNat,Format.az,Series.lin] using (ha.neg.prod hb).divide 25

theorem Format.Valid.factor (ha : F.Valid x y a w) (hb : F.Valid x y b d) (k : ℕ) :
    F.Valid x y (F.factor a b k)
      (∫ u in (0:ℝ)..1, expo (Series.lin w d) (Series.sq d) u*u^k) :=
  (ha.az hb).integral (hb.az hb) k

theorem Format.Valid.core (ha : F.Valid x y a w) (hb : F.Valid x y b d) (k : ℕ) :
    F.Valid x y (F.core a b k) (moments w w d k) := by
  change F.Valid x y _ (Series.term w w d k)
  rw [Series.normalize,Series.scale,sub_self,zero_div,Real.exp_zero,one_mul]
  exact (hb.pow _).prod (ha.factor hb k)

theorem Format.Valid.block (ha : F.Valid x y a w) (hb : F.Valid x y b d)
    (hc : F.Valid x y c (Real.exp ((z^2-w^2)/50))) (k : ℕ) :
    F.Valid x y (F.block a b c k) (Series.term z w d k) := by
  rw [Series.normalize,Series.scale,mul_assoc]
  exact hc.prod ((hb.pow _).prod (ha.factor hb k))

def Format.near (F : Format) (a : Model) (q : Sign.Grid) (r : ℤ) : Bool :=
  match a with
  | none => false
  | some p => decide (Pack.box F.m F.n q ∧ F.size p + Pack.wt q < cap F.w ∧
      p.r + norm F.w F.m F.n (p.u-(F.ofGrid q).u) ≤ r)

theorem Format.Valid.near (ha : F.Valid x y a w) {q : Sign.Grid} {r : ℤ} (h : F.near a q r) :
    |w*F.D-4*Sign.surface x y 0 q| ≤ (r:ℝ) := by
  cases a with
  | none => contradiction
  | some p =>
    simp only [Format.near,decide_eq_true_eq] at h
    exact ((some.mp ha).grid_distance h.1 h.2.1).trans (by exact_mod_cast h.2.2)

#print axioms Format.Valid.core
#print axioms Format.Valid.block
#print axioms Format.Valid.near
end AppendixE.Lane
