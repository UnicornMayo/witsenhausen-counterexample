import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- The two-ray rule for a finite sum of integer harmonic prices.
   All divisions are Euclidean integer divisions with positive denominator.
   No claims about the input likelihoods or the certificate tree are assumed. -/
namespace Rays
open Finset

def price (u v : ℤ) : ℤ := (u*v)/(u+v)

/-- The price of any ray is bounded by the quadratic loss at the
    least-squares report for the interior weights, after clearing denominators. -/
theorem test {u v : ℤ} (hu : 0 < u) (hv : 0 < v) (x y : ℤ) :
    price u v * (x+y)^2 ≤ u*y^2 + v*x^2 := by
  have h := add_pos hu hv
  have hq : price u v * (u+v) ≤ u*v := Int.ediv_mul_le _ h.ne'
  apply (mul_le_mul_iff_left₀ h).mp
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (x+y)), sq_nonneg (u*y-v*x)]

theorem node {a b c d x y p q D : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 < D)
    (ex : p*a + q*c = D*x) (ey : p*b + q*d = D*y) :
    p * price a b + q * price c d ≤ D * (price x y + 1) := by
  have h : x*y < (price x y+1)*(x+y) := Int.lt_ediv_add_one_mul_self _ (add_pos hx hy)
  apply (mul_le_mul_iff_left₀ (show 0 < (x+y)^2 by positivity)).mp
  have h₁ := mul_le_mul_of_nonneg_left (test ha hb x y) hp
  have h₂ := mul_le_mul_of_nonneg_left (test hc hd x y) hq
  have h₃ := mul_le_mul_of_nonneg_left h.le (show 0 ≤ D*(x+y) by positivity)
  linarith only [h₁,h₂,h₃,congrArg (fun t => t*y^2) ex,congrArg (fun t => t*x^2) ey]

def credit {ι : Type*} (s : Finset ι) (u v : ι → ℤ) (x y : ℤ) :=
  ∑ i ∈ s, price (x*u i) (y*v i)

/-- Lower values r and t may be minima across any number of spacings.
    The same two integer slopes then work for each spacing. -/
theorem plane {ι : Type*} (s : Finset ι) (u v : ι → ℤ)
    (hu : ∀ i ∈ s, 0 < u i) (hv : ∀ i ∈ s, 0 < v i)
    {a b c d x y r t : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y)
    (hD : 0 < a*d-c*b) (hp : 0 ≤ x*d-c*y) (hq : 0 ≤ a*y-x*b)
    (hr : r ≤ credit s u v a b) (ht : t ≤ credit s u v c d) :
    ((r*d-t*b)/(a*d-c*b))*x + ((t*a-r*c)/(a*d-c*b))*y - (s.card : ℤ) ≤
      credit s u v x y := by
  let D := a*d-c*b
  let p := x*d-c*y
  let q := a*y-x*b
  have hsum : p * credit s u v a b + q * credit s u v c d ≤
      D * (credit s u v x y + (s.card : ℤ)) := by
    have f (i : ι) (hi : i ∈ s) :
        p * price (a*u i) (b*v i) + q * price (c*u i) (d*v i) ≤
          D * (price (x*u i) (y*v i) + 1) := by
      apply node (mul_pos ha (hu i hi)) (mul_pos hb (hv i hi))
        (mul_pos hc (hu i hi)) (mul_pos hd (hv i hi))
        (mul_pos hx (hu i hi)) (mul_pos hy (hv i hi)) hp hq hD
      · ring
      · ring
    have g := sum_le_sum f
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib,
      sum_const, nsmul_eq_mul, mul_one] at g
    exact g
  have half := add_le_add (mul_le_mul_of_nonneg_left hr hp) (mul_le_mul_of_nonneg_left ht hq)
  have joint := half.trans hsum
  dsimp [p,q,D] at joint
  have h₁ := mul_le_mul_of_nonneg_right (Int.ediv_mul_le (r*d-t*b) hD.ne') hx.le
  have h₂ := mul_le_mul_of_nonneg_right (Int.ediv_mul_le (t*a-r*c) hD.ne') hy.le
  apply (mul_le_mul_iff_left₀ hD).mp
  linarith only [joint,h₁,h₂]

end Rays
