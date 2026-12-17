import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint concavity and positive homogeneity of the harmonic overlap.
The test at one fixed report gives an upper bound on every other
overlap. Equality at that report proves the concavity inequality
without taking derivatives. Both zero weights are allowed. -/
namespace RayFloor

def H (x y : ℚ) : ℚ := x*y/(x+y)

theorem test_report {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℚ) :
    H a b * (x+y)^2 ≤ a*y^2 + b*x^2 := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · rw [show a = 0 by linarith, show b = 0 by linarith]
    simp [H]
  · unfold H
    field_simp
    nlinarith only [sq_nonneg (a*y-b*x)]

theorem harmonic_blend {a b c d x y p q D : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ex : p*a+q*c = D*x) (ey : p*b+q*d = D*y) :
    p*H a b + q*H c d ≤ D*H x y := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have h₁ : H a b ≤ a := by simpa using test_report ha hb 0 1
    have h₂ : H c d ≤ c := by simpa using test_report hc hd 0 1
    have hx' : x = 0 := by linarith
    calc
      _ ≤ p*a + q*c := add_le_add (mul_le_mul_of_nonneg_left h₁ hp)
          (mul_le_mul_of_nonneg_left h₂ hq)
      _ = _ := by rw [ex, hx']; simp [H]
  · have h₁ := mul_le_mul_of_nonneg_left (test_report ha hb x y) hp
    have h₂ := mul_le_mul_of_nonneg_left (test_report hc hd x y) hq
    have he : D*H x y*(x+y)^2 = D*x*y*(x+y) := by
      unfold H
      field_simp
    apply (mul_le_mul_iff_left₀ (show 0 < (x+y)^2 by positivity)).mp
    rw [he]
    linarith only [h₁,h₂,congrArg (fun z => z*y^2) ex,congrArg (fun z => z*x^2) ey]

theorem floor_fraction (m n : ℕ) :
    ((m/n:ℕ):ℚ) ≤ (m:ℚ)/n ∧ (m:ℚ)/n ≤ ((m/n:ℕ):ℚ)+1 := by
  by_cases h : n = 0
  · simp [h]
  have hn : (0:ℚ) < n := by positivity
  rw [le_div_iff₀ hn, div_le_iff₀ hn]
  constructor
  · exact_mod_cast Nat.div_mul_le_self m n
  · rw [add_mul, one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a:=m) (by omega : 0 < n)).le

end RayFloor
