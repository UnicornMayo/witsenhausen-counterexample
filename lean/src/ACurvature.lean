import ACurve
import AFreeMoments

/-!
A Gaussian curvature certificate independent of any Mills ratio estimate.
For b > 0 and a polynomial H(v), take N = H(−b)². The polynomial
  P(v) = −2N + 4b (N − H(v)²)/(v+b)
satisfies
  (v+b) [N ((v+b)u² − 4yu + 2) − P(v)]
    = N ((v+b)u − 2y)² + 4b H(v)²
when v = y². The right side is nonnegative for every error u.
Choose H(y²) to be the degree-16 probabilists' Hermite polynomial.
The certificate checks both polynomial identities, then integrates
the lower bounds by the Gaussian even-moment recurrence.
-/

noncomputable section
namespace AppendixA
open MeasureTheory
set_option maxHeartbeats 5200000
set_option maxRecDepth 7500
namespace Curvature

def moment : ℕ → ℝ
  | 0 => 1
  | n+1 => ((2:ℝ)*n+1)*moment n

theorem gaussian_moment (n : ℕ) : (∫ y, Free.basis (2*n) y) = moment n := by
  induction n with
  | zero => exact Free.mass
  | succ n ih =>
    rw [Nat.mul_succ,Free.recur,ih,moment]
    push_cast
    rfl

def poly : List ℤ → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | c::cs, n, y => c*y^(2*n) + poly cs (n+1) y

def avg : List ℤ → ℕ → ℝ
  | [], _ => 0
  | c::cs, n => c*moment n + avg cs (n+1)

theorem gaussian_poly (cs : List ℤ) (n : ℕ) :
    Integrable (fun y => poly cs n y*phi y) volume ∧
    (∫ y, poly cs n y*phi y) = avg cs n := by
  induction cs generalizing n with
  | nil => simp [poly,avg]
  | cons c cs ih =>
    obtain ⟨hi,he⟩ := ih (n+1)
    have h0 := (Free.integ (2*n)).const_mul (c:ℝ)
    have eq : (fun y => poly (c::cs) n y*phi y) =
        (fun y => (c:ℝ)*Free.basis (2*n) y + poly cs (n+1) y*phi y) := by
      funext y
      rw [poly,Free.basis]
      ring
    rw [eq,integral_add h0 hi,integral_const_mul,gaussian_moment,he,avg]
    exact ⟨h0.add hi,rfl⟩

def H (v : ℝ) := 2027025 - 16216200*v + 18918900*v^2 - 7567560*v^3 +
  1351350*v^4 - 120120*v^5 + 5460*v^6 - 120*v^7 + v^8

def L2 : List ℤ :=
  [77212781536621502, -76958034054882752, 37120363791501376, -15983123499838688,
   5556212347433344, -1455488901740672, 278472489331936, -38534291313968,
   3848474589184, -276801104192, 14242117696, -516380768, 12817984, -206432, 1936, -8]

def L3 : List ℤ :=
  [645612626234494332, -430150930787690388, 142024990359956796, -44764605057406932,
   12486185616649644, -2839444600240548, 497209571875116, -65034570606372,
   6259519134324, -439070187708, 22198294836, -794753532, 19545444, -312588, 2916, -12]

def Valid (b N : ℝ) (cs : List ℤ) :=
  ∀ y : ℝ, (y^2+b)*poly cs 0 y =
    N*(-2*(y^2+b)+4*b)-4*b*(H (y^2))^2

theorem test2 : Valid 2 38614608429012001 L2 := by
  intro y
  norm_num [poly,H,L2]
  ring

theorem test3 : Valid 3 322814530777948416 L3 := by
  intro y
  norm_num [poly,H,L3]
  ring

theorem pointwise {b N : ℝ} {cs : List ℤ} (hb : 0 < b) (hn : 0 < N)
    (ht : Valid b N cs) (u y : ℝ) :
    poly cs 0 y ≤ N*((y^2-1)*u^2-4*y*u+2+(b+1)*u^2) := by
  apply le_of_mul_le_mul_left _ (show 0 < y^2+b by positivity)
  linarith only [ht y,mul_nonneg hn.le (sq_nonneg ((y^2+b)*u - 2*y)),
    mul_nonneg hb.le (sq_nonneg (H (y^2)))]

theorem apply_test {g : ℝ → ℝ} (hg : Estimator g) (x : ℝ)
    (hi : Integrable (curveAt g x) volume)
    {b N : ℝ} {cs : List ℤ} (hb : 0 < b) (hn : 0 < N)
    (ht : Valid b N cs) :
    avg cs 0 ≤ N*(curve g x+(b+1)*risk g x) := by
  obtain ⟨hp,he⟩ := gaussian_poly cs 0
  have hr := (hg.int_risk x).const_mul (b+1)
  have h : (∫ y, poly cs 0 y*phi y) ≤
      ∫ y, N*(curveAt g x y + (b+1)*riskAt g x y) := by
    apply integral_mono hp ((hi.add hr).const_mul N)
    intro y
    simp only [Pi.add_apply,curveAt,riskAt]
    linarith only [mul_le_mul_of_nonneg_right (pointwise hb hn ht (err g x y) y) (phi_pos y).le]
  rw [he,integral_const_mul,integral_add hi hr,integral_const_mul] at h
  exact h

theorem avg2 : avg L2 0 = 39816179153688678 := by norm_num [avg,moment,L2]
theorem avg3 : avg L3 0 = 400362248732954112 := by norm_num [avg,moment,L3]

end Curvature
open Curvature

theorem Estimator.curvature {g : ℝ → ℝ} (hg : Estimator g) (x : ℝ)
    (hi : Integrable (curveAt g x) volume) :
    1.031 - 3 * risk g x ≤ curve g x ∧ 1.24 - 4 * risk g x ≤ curve g x := by
  have h2 := apply_test hg x hi (by norm_num) (by norm_num) test2
  have h3 := apply_test hg x hi (by norm_num) (by norm_num) test3
  rw [avg2] at h2
  rw [avg3] at h3
  constructor
  · linarith only [h2]
  · linarith only [h3]

#print axioms Estimator.curvature
end AppendixA
