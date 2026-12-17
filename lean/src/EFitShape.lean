import EFitHermite
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! Scalar risk comparison. P and F use the normalization H_j/j!. -/
noncomputable section
namespace AppendixE.Fit.Scalar
open Real Set Pair
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500

def D (x y B : ℝ) := F₂ (x+y) x B - 0.936*F₃ (x+y) x B - 0.468*B^2
def R1 (x y B w : ℝ) := (D x y B + w)/0.855
def R2 (k a₀ a v : ℝ) := k*(1+a₀*(a-a₀))*(1+(a₀*v)^2/2+(a₀*v)^4/24)
def F4 (x y B : ℝ) := y*(x^4-6*B*x^2+3*B^2)/24-(2-B)*(x^3-3*B*x)/6
def W (x y B t : ℝ) := (y-(2-B)*t)*(4-x*t+B*t^2)+(2-B)*t
def T (x y B R t : ℝ) := R*W x y B t+4*y*F4 x y B
  -(2-B)*t*(x*F₃ (x+y) x B-B*F₂ (x+y) x B)
  -B*t*(y-(2-B)*t)*F₃ (x+y) x B
def G (x y B R : ℝ) :=
  R*(x*y+3*(2-B)-0.78*(B*y+(2-B)*x)+3*B*(2-B)*0.39^2) +
  (2-B)*(x*F₃ (x+y) x B-B*F₂ (x+y) x B)+B*(y-0.78*(2-B))*F₃ (x+y) x B
def H (x y B R : ℝ) := T x y B R 0.39
def residual (x y B R t : ℝ) :=
  val (x+y) t x B -
    (F₀ (x+y) x + F₁ (x+y) x B*t + F₂ (x+y) x B*t^2+F₃ (x+y) x B*t^3) + R*t^4

structure Pass (x y B R : ℝ) : Prop where
  third : 0 ≤ F₃ (x+y) x B
  pos : 0 ≤ R
  edge : 0 ≤ H x y B R
  grad : 0 ≤ G x y B R

theorem pass {x y B R t : ℝ} (hx : 2.12 ≤ x) (hy : 2.12 ≤ y) (hb : B ∈ Icc (0:ℝ) 1)
    (h : Pass x y B R) (ht : t ≤ 0.39) : 0 ≤ T x y B R t := by
  have b := hb.1
  have c : 0 ≤ 2-B := by linarith [hb.2]
  have p := h.pos
  have l : 0 ≤ 0.39-t := sub_nonneg.mpr ht
  have e : 0 ≤ B*y+(2-B)*x-3*B*(2-B)*0.39 := by
    linarith only [mul_le_mul_of_nonneg_left hy b,mul_le_mul_of_nonneg_left hx c,sq_nonneg (1-B)]
  have hn : 0 ≤ H x y B R + G x y B R*(0.39-t) +
      ((B*y+(2-B)*x-3*B*(2-B)*0.39)*R + B*(2-B)*F₃ (x+y) x B)*(0.39-t)^2 +
      B*(2-B)*R*(0.39-t)^3 := by
    have := h.edge; have := h.grad; have := h.third; positivity
  exact hn.trans (le_of_eq (by unfold H T W G;ring))

end AppendixE.Fit.Scalar
