import EBitLines

/-! Both chart inputs as sparse rational grids, with the exact change
of variables to the four degree-32 scalar lines. -/
noncomputable section
namespace AppendixE.Lane.Geometry
open Sign End.Ref Fit.Compare
open Fit.Ball (unit)
set_option maxHeartbeats 2300000

inductive Axis where | innerZ | innerY | outerZ | outerY

def format : Axis → Format
  | .innerZ | .innerY => ⟨240,15,15,92⟩
  | .outerZ | .outerY => ⟨240,23,21,92⟩

def input : Axis → Model
  | .innerZ => (format .innerZ).gridIn [[-15,15]] 8
  | .innerY => (format .innerY).gridIn [[1031,375],[246]] 200
  | .outerZ => (format .outerZ).gridIn [[17,17]] 2
  | .outerY => (format .outerY).gridIn [[43649,24220,255],[3279,-420,-255]] 2800

def realInput (x y : ℝ) : Axis → ℝ
  | .innerZ => (edge .inner x y).z
  | .innerY => (edge .inner x y).w
  | .outerZ => (edge .outer x y).z
  | .outerY => (edge .outer x y).w

def normAxis (x y : ℝ) : Axis → ℝ
  | .innerZ => -x
  | .innerY => (375*x+246*y)/621
  | .outerZ => x
  | .outerY => (24220*x+255*Cheb.T 2 x+(3279-420*x-255*Cheb.T 2 x)*y)/28429

def liftArg (x y : ℝ) (a : Axis) :=
  match a with
  | .innerZ => -realInput x y a
  | _ => realInput x y a

def lineValue (x : ℝ) : Axis → ℝ
  | .innerZ => (15+15*x)/8
  | .innerY => (1031+621*x)/200
  | .outerZ => (17+17*x)/2
  | .outerY => (43649+28429*x)/2800

variable {x y : ℝ}

theorem Ttwo (hx : x ∈ unit) : Cheb.T 2 x = 2*x^2-1 := by
  have h := Cheb.recurrence hx 0
  rw [Cheb.zero,Cheb.one hx] at h
  linarith only [h]

theorem normAxis_unit (hx : x ∈ unit) (hy : y ∈ unit) (i : Axis) :
    normAxis x y i ∈ unit := by
  cases i with
  | innerZ => exact ⟨by simp only [normAxis];linarith [hx.2],by simp only [normAxis];linarith [hx.1]⟩
  | innerY => constructor <;> simp only [normAxis] <;> linarith [hx.1,hx.2,hy.1,hy.2]
  | outerZ => exact hx
  | outerY =>
    obtain ⟨ha,hb⟩ := abs_le.mp (Cheb.bound 2 x)
    have hu : 0 ≤ 3279-420*x-255*Cheb.T 2 x := by linarith [hx.2]
    have hlo := mul_le_mul_of_nonneg_left hy.1 hu
    have hhi := mul_le_mul_of_nonneg_left hy.2 hu
    constructor <;> simp only [normAxis] <;> linarith [hx.1,hx.2]

theorem lift_identity (hx : x ∈ unit) (y : ℝ) (i : Axis) :
    lineValue (normAxis x y i) i = liftArg x y i := by
  cases i <;>
    simp [lineValue,normAxis,liftArg,realInput,edge,sourceMean,distance,Fit.Compare.lower,
      Face.lo,Face.hi,Ttwo hx] <;> ring

theorem input_valid (hx : x ∈ unit) (hy : y ∈ unit) (i : Axis) :
    (format i).Valid x y (input i) (realInput x y i) := by
  have aux (p : Grid) (d : ℤ) (hd : 0<d) (i : Axis)
      (hp : input i = (format i).gridIn p d)
      (hv : surface x y 0 p/d = realInput x y i) :
      (format i).Valid x y (input i) (realInput x y i) := by
    rw [hp,←hv]
    exact Format.Valid.gridIn p hd
  cases i
  case' innerZ => apply aux [[-15,15]] 8 (by decide) _ rfl
  case' innerY => apply aux [[1031,375],[246]] 200 (by decide) _ rfl
  case' outerZ => apply aux [[17,17]] 2 (by decide) _ rfl
  case' outerY => apply aux [[43649,24220,255],[3279,-420,-255]] 2800 (by decide) _ rfl
  all_goals
    simp [surface,series,Cheb.one hx,Cheb.one hy,Ttwo hx,realInput,edge,sourceMean,
      distance,Fit.Compare.lower,Face.lo,Face.hi]
    ring

def scalarModel : Axis → Point → Field → Model
  | .innerZ => model0
  | .innerY => model1
  | .outerZ => model2
  | .outerY => model3

theorem lift_certified (hx : x ∈ unit) (hy : y ∈ unit) (a : Axis) (i : Point) (j : Field) :
    Certified scalar (normAxis x y a) 0 (scalarModel a i j) (value (liftArg x y a) i j) (10^13) := by
  rw [←lift_identity hx y a]
  have h := normAxis_unit hx hy a
  cases a with
  | innerZ => exact certified0 h 0 i j
  | innerY => exact certified1 h 0 i j
  | outerZ => exact certified2 h 0 i j
  | outerY => exact certified3 h 0 i j

#print axioms input_valid
#print axioms lift_certified
end AppendixE.Lane.Geometry
