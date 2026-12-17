import AElement
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Lipschitz and convexity bounds on the Gaussian reference radius. -/
noncomputable section
namespace AppendixE.Ref
open Real Set
set_option maxHeartbeats 1500000

def f (x : ℝ) := √(1+x^2)
def R (x : ℝ) := 2.244 + f ((x+6.8)*5/106)
def fixed (z d : ℝ) := R z + R (-z-d)
def byMid (m d : ℝ) := R (m-d/2) + R (-m-d/2)

theorem fpos (x : ℝ) : 0 < f x := by unfold f; positivity
theorem fsq (x : ℝ) : f x ^ 2 = 1+x^2 := Real.sq_sqrt (by positivity)
theorem dot {x y : ℝ} (hn : x ≠ y) : 1+x*y < f x*f y := by
  have hs : (1+x*y)^2 < (f x*f y)^2 := by
    rw [mul_pow,fsq,fsq]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  nlinarith only [hs,mul_pos (fpos x) (fpos y)]

theorem lip (x y : ℝ) : |f x - f y| ≤ |x-y| := by
  by_cases h : x = y
  · simp [h]
  have hsq : (f x-f y)^2 ≤ (x-y)^2 := by
    nlinarith only [dot h, fsq x, fsq y]
  nlinarith only [hsq, sq_abs (f x - f y), sq_abs (x-y),abs_nonneg (x-y)]

theorem jensen {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b=1) (hne : x ≠ y) :
    f (a*x+b*y) < a*f x+b*f y := by
  have hs : f (a*x+b*y)^2 < (a*f x+b*f y)^2 := by
    rw [fsq]
    nlinarith only [congrArg (fun t : ℝ => t^2) h,
      congrArg (fun t : ℝ => a^2*t) (fsq x), congrArg (fun t : ℝ => b^2*t) (fsq y),
      mul_lt_mul_of_pos_left (dot hne) (mul_pos ha hb)]
  nlinarith only [hs, add_pos (mul_pos ha (fpos x)) (mul_pos hb (fpos y))]

theorem Rlip (x y : ℝ) : |R x-R y| ≤ |x-y| *5/106 := by
  unfold R
  rw [add_sub_add_left_eq_sub]
  apply (lip _ _).trans
  rw [← sub_div,← sub_mul,add_sub_add_right_eq_sub,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5),abs_of_pos (by norm_num : (0:ℝ)<106)]

theorem Rconv {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b=1) (hne : x ≠ y) :
    R (a*x+b*y) < a*R x+b*R y := by
  have hv : (a*x+b*y+6.8)*5/106 = a*((x+6.8)*5/106)+b*((y+6.8)*5/106) := by linarith
  unfold R
  rw [hv]
  linarith only [h,jensen ha hb h (show (x+6.8)*5/106 ≠ (y+6.8)*5/106 from
    fun hh => hne (by linarith))]

theorem Rweak {a b : ℝ} (x y : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a+b=1) :
    R (a*x+b*y) ≤ a*R x+b*R y := by
  rcases eq_or_ne x y with rfl|hne
  · rw [← add_mul,h,one_mul,← add_mul,h,one_mul]
  exact (Rconv ha hb h hne).le

end AppendixE.Ref
