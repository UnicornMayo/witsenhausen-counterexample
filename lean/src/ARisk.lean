import ABase
import ATailDCT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Pointwise estimator risks. All Gaussian integrals here use unit noise. -/
noncomputable section
namespace AppendixA
open MeasureTheory Real
set_option maxHeartbeats 1100000

structure Estimator (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |g x| ≤ K*(1+|x|)

def err (g : ℝ → ℝ) (s y : ℝ) := g (s+y)-s
def riskAt (g : ℝ → ℝ) (s y : ℝ) := (err g s y)^2*phi y
def slopeAt (g : ℝ → ℝ) (s y : ℝ) := (y*(err g s y)^2-2*err g s y)*phi y
def markAt (g : ℝ → ℝ) (s y : ℝ) := mask y * riskAt g s y

def risk (g : ℝ → ℝ) (s : ℝ) := ∫ y, riskAt g s y
def slope (g : ℝ → ℝ) (s : ℝ) := ∫ y, slopeAt g s y
def mark (g : ℝ → ℝ) (s : ℝ) := ∫ y, markAt g s y

theorem phi_pos (y : ℝ) : 0 < phi y := by unfold phi; positivity

theorem phi_integral : (∫ y, phi y) = 1 := by
  have h : phi = fun x => exp (-(1/2:ℝ)*x^2) / √(2*π) := by
    funext x
    unfold phi
    rw [show -x^2/2 = -(1/2:ℝ)*x^2 by ring]
  rw [h,integral_div,integral_gaussian,show π/(1/2) = 2*π by ring,div_self (by positivity)]

theorem int_moment (n : ℕ) : Integrable (fun y : ℝ => y^n * phi y) volume := by
  have hi := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
    (s:=(n:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) n] : -1 < (n:ℝ))).div_const (√(2*π))
  convert hi using 1
  ext y
  rw [rpow_natCast,phi,show -(1/2:ℝ)*y^2 = -y^2/2 by ring]
  ring

theorem risk_nonneg (g : ℝ → ℝ) (s : ℝ) : 0 ≤ risk g s :=
  integral_nonneg fun y => mul_nonneg (sq_nonneg _) (phi_pos y).le

theorem mark_nonneg (g : ℝ → ℝ) (s : ℝ) : 0 ≤ mark g s :=
  integral_nonneg fun y =>
    mul_nonneg (by unfold mask; positivity) (mul_nonneg (sq_nonneg _) (phi_pos y).le)

namespace Estimator
variable {g : ℝ → ℝ} (hg : Estimator g)
include hg

theorem err_sq (s : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y, (err g s y)^2 ≤ K*(1+y^2) := by
  obtain ⟨k,hk,hb⟩ := hg.growth
  let B := k*(1+|s|)+|s|
  refine ⟨2*(B^2+k^2),by positivity,?_⟩
  intro y
  have hx : |err g s y| ≤ B+k*|y| := by
    unfold err B
    linarith only [abs_sub (g (s+y)) s, hb (s+y),mul_le_mul_of_nonneg_left (abs_add_le s y) hk]
  have hs := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have h := sq_nonneg (B-k*|y|)
  nlinarith only [hs,h,sq_nonneg k,sq_nonneg (B*y),
    congrArg (fun a => k^2*a) (sq_abs y)]

theorem int_risk (s : ℝ) : Integrable (riskAt g s) volume := by
  obtain ⟨k,_,hb⟩ := hg.err_sq s
  apply ((Tail.int_phi.add (int_moment 2)).const_mul k).mono_nonneg
  · have mg := hg.measurable
    unfold riskAt err phi
    fun_prop
  · exact Filter.Eventually.of_forall (fun y => mul_nonneg (sq_nonneg _) (phi_pos y).le)
  · refine Filter.Eventually.of_forall fun y => ?_
    change (err g s y)^2*phi y ≤ k*(phi y+y^2*phi y)
    linarith only [mul_le_mul_of_nonneg_right (hb y) (phi_pos y).le]

theorem int_slope (s : ℝ) : Integrable (slopeAt g s) volume := by
  obtain ⟨k,_,hb⟩ := hg.err_sq s
  have hi := (((Tail.int_phi.const_mul 2).add ((int_moment 2).const_mul 3)).add
    (int_moment 4)).const_mul k
  apply (hi.add Tail.int_phi).mono'
  · have mg := hg.measurable
    unfold slopeAt err phi
    fun_prop
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs,slopeAt,abs_mul,abs_of_pos (phi_pos y)]
    have h : |y*err g s y^2-2*err g s y| ≤ k*(2+3*y^2+y^4)+1 := by
      have h₁ := mul_le_mul_of_nonneg_left (hb y) (by positivity : 0 ≤ 2+y^2)
      apply abs_le.mpr
      constructor <;> linarith only [h₁,sq_nonneg (err g s y-1),sq_nonneg (err g s y+1),
        mul_nonneg (sq_nonneg (y-1/2)) (sq_nonneg (err g s y)),
        mul_nonneg (sq_nonneg (y+1/2)) (sq_nonneg (err g s y)),sq_nonneg (err g s y)]
    change _ ≤ k*(2*phi y+3*(y^2*phi y)+y^4*phi y)+phi y
    linarith only [mul_le_mul_of_nonneg_right h (phi_pos y).le]

theorem int_mark (s : ℝ) : Integrable (markAt g s) volume := by
  apply (hg.int_risk s).mono_nonneg
  · have mg := hg.measurable
    unfold markAt mask riskAt err phi
    fun_prop
  · exact Filter.Eventually.of_forall fun y => mul_nonneg (by unfold mask; positivity)
      (mul_nonneg (sq_nonneg _) (phi_pos y).le)
  · exact Filter.Eventually.of_forall fun y =>
      mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (phi_pos y).le)
        (by unfold mask; exact div_le_self (by norm_num) (by linarith [exp_pos (5-y^2)]))

theorem mark_le_risk (s : ℝ) : mark g s ≤ risk g s :=
  integral_mono (hg.int_mark s) (hg.int_risk s) fun y =>
    mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (phi_pos y).le)
      (by unfold mask; exact div_le_self (by norm_num) (by linarith [exp_pos (5-y^2)]))

end Estimator
end AppendixA
