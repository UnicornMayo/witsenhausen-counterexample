import EFitLaneExp
import EBitInverse
import EFitProgramChart

/-! Packed inputs. Rational constants incur at most one unit of
error. Every coefficient conversion, including the two supplied
witness slopes, is bounded in the absolute coefficient norm. -/
noncomputable section
namespace AppendixE.Lane
open Sign Fit.Code
set_option maxHeartbeats 3400000
set_option maxRecDepth 9800

def Format.rationalNum (F : Format) (u v : ℤ) : Model :=
  if 0 < v ∧ |u*F.D/v| < cap F.w then some (F.constant (u*F.D/v) 1) else none

def Format.decimal (F : Format) (n : ℕ) (s : Bool) (k : ℕ) : Model :=
  if s then F.rationalNum n (10^k) else F.int (↑(n*10^k:ℕ))

def Format.roundGrid (F : Format) (p : Grid) (E : ℤ) : Grid :=
  p.map fun row => row.map fun c => c*F.D/(4*E)

def Format.gridDebit (F : Format) (p t : Grid) (E : ℤ) : ℤ :=
  let e : ℤ := Exact.tailError (Fit.Ball.scale F.D p)
    (Fit.Ball.scale E (Fit.Ball.scale 4 t));
  -((-e)/E)

def Format.gridIn (F : Format) (p : Grid) (E : ℤ) : Model :=
  let t := F.roundGrid p E
  Format.extend (F.hint t) (F.gridDebit p t E)

def Format.xcoord (F : Format) := F.gridIn [[0,1]] 1
def Format.ycoord (F : Format) := F.gridIn [[],[1]] 1
def Format.slope (F : Format) (f : Face) :=
  if f=.inner then F.gridIn Price.slope0 Price.slopeScale0
  else F.gridIn Price.slope1 Price.slopeScale1

def Format.input (F : Format) : Leaf → Model
  | .X => F.xcoord
  | .Y => F.ycoord
  | .nat n => F.int n
  | .sci n s k => F.decimal n s k
  | .slope f => F.slope f

variable {F : Format} {x y : ℝ} {E : ℤ}
theorem Format.Valid.rationalNum (u : ℤ) {v : ℤ} (hv : 0 < v) :
    F.Valid x y (F.rationalNum u v) ((u:ℝ)/v) := by
  unfold Format.rationalNum
  split
  next h =>
    apply some.mpr
    apply Format.Holds.rational hv h.2
    rw [one_mul,mul_comm (u*F.D/v),←Int.emod_def,abs_of_nonneg (Int.emod_nonneg _ hv.ne')]
    exact (Int.emod_lt_of_pos _ hv).le
  exact fail

theorem Format.Valid.decimal (n : ℕ) (s : Bool) (k : ℕ) :
    F.Valid x y (F.decimal n s k) (OfScientific.ofScientific n s k) := by
  rw [NNRatCast.ofScientific_eq_ite,Format.decimal]
  split
  · rw [NNRat.divNat_eq_div]
    push_cast
    simpa only [Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] using
      Format.Valid.rationalNum (F:=F) (x:=x) (y:=y) (n:ℤ) (v:=10^k) (by positivity)
  simpa only [NNRat.cast_natCast] using Format.Valid.nat (F:=F) (x:=x) (y:=y) (n*10^k)

theorem Format.Valid.gridIn (p : Grid) (hE : 0 < E) :
    F.Valid x y (F.gridIn p E) (surface x y 0 p/E) := by
  let t := F.roundGrid p E
  have hh := (Fit.Ball.Holds.exact p E x y).rebase (q:=Fit.Ball.scale 4 t)
    (T:=F.gridDebit p t E) hE F.dpos (by
      rw [zero_mul,zero_add,mul_comm]
      exact ceil_le _ _ hE)
  unfold Fit.Ball.Holds Fit.Ball.Close Fit.Ball.value at hh
  rw [Fit.Ball.surface_scale,Int.cast_ofNat] at hh
  exact (Format.Valid.hint t).extend ((le_div_iff₀ (by exact_mod_cast F.dpos :
    (0:ℝ)<F.D)).mp hh)

theorem Format.Valid.xcoord (hx : x ∈ Fit.Ball.unit) :
    F.Valid x y F.xcoord x := by
  simpa [Format.xcoord,surface,series,Cheb.one hx] using
    Format.Valid.gridIn (F:=F) (x:=x) (y:=y) [[0,1]] (E:=1) (by decide)
theorem Format.Valid.ycoord (hy : y ∈ Fit.Ball.unit) :
    F.Valid x y F.ycoord y := by
  simpa [Format.ycoord,surface,series,Cheb.one hy] using
    Format.Valid.gridIn (F:=F) (x:=x) (y:=y) [[],[1]] (E:=1) (by decide)
theorem Format.Valid.slope (f : Face) :
    F.Valid x y (F.slope f) (Fit.Compare.slopeValue f x y) := by
  unfold Format.slope Fit.Compare.slopeValue
  split
  · simpa only [Price.slopeValue0,Int.cast_natCast] using
      Format.Valid.gridIn (F:=F) (x:=x) (y:=y) Price.slope0 (E:=Price.slopeScale0) (by decide)
  simpa only [Price.slopeValue1,Int.cast_natCast] using
    Format.Valid.gridIn (F:=F) (x:=x) (y:=y) Price.slope1 (E:=Price.slopeScale1) (by decide)
theorem Format.Valid.input (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) (c : Leaf) :
    F.Valid x y (F.input c) (c.val x y) := by
  cases c with
  | X => exact xcoord hx
  | Y => exact ycoord hy
  | nat n => exact nat n
  | sci n s k => exact decimal n s k
  | slope f => exact slope f

#print axioms Format.Valid.input
end AppendixE.Lane
