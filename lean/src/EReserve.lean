import AElement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Weighted comparison for a directional Hessian with a correction of
rank at most two. The dimension is arbitrary. -/
noncomputable section
namespace AppendixE.Rank
open Finset
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] {κ ρ : ℝ} {D γ h t : ι → ℝ}

def major (h t : ι → ℝ) (i : ι) := (5/8)*h i+(4/5)*t i

theorem cauchy (hd : ∀ i, 0 < D i) (hg : ∀ i, 0 < γ i) (u w : ι → ℝ) :
    (∑ i, w i*u i)^2 ≤ (∑ i, γ i*w i^2 / D i)*(∑ i, D i*u i^2/γ i) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ ?_ ?_ ?_
  · intro i _
    exact div_nonneg (mul_nonneg (hg i).le (sq_nonneg _)) (hd i).le
  · intro i _
    exact div_nonneg (mul_nonneg (hd i).le (sq_nonneg _)) (hg i).le
  intro i _
  apply le_of_eq
  have h₁ := hd i
  have h₂ := hg i
  field_simp

end AppendixE.Rank

/-! E.8. Diagonal comparison in any finite dimension, at an arbitrary
positive scale ξ. The same inequality includes the six-row benchmark. -/
noncomputable section
namespace WitsExt.Curvature
open Finset AppendixE.Rank
variable {ι : Type*} [Fintype ι] {κ ρ ξ : ℝ} {D γ h t : ι → ℝ}

def score (ξ : ℝ) (h t : ι → ℝ) (i : ι) := ξ*h i + (2*ξ)⁻¹*t i

theorem completed_square (hx : 0 < ξ) (a b : ℝ) :
    (ξ*a+(2*ξ)⁻¹*b)^2 - 2*a*b = (ξ*a-(2*ξ)⁻¹*b)^2 := by
  field_simp
  ring

theorem loss (hx : 0 < ξ) (hk : 0 ≤ κ) (hd : ∀ i, 0 < D i) (hg : ∀ i, 0 < γ i)
    (hc : κ * (∑ i, γ i * (score ξ h t i)^2 / D i) ≤ ρ) (u : ι → ℝ) :
    2*κ*(∑ i, h i*u i)*(∑ i, t i*u i) ≤ ρ * ∑ i, D i*u i^2/γ i := by
  let a := ∑ i, h i*u i
  let b := ∑ i, t i*u i
  have pos : 0 ≤ ∑ i, D i*u i^2/γ i :=
    sum_nonneg fun i _ => div_nonneg (mul_nonneg (hd i).le (sq_nonneg _)) (hg i).le
  have expand : ∑ i, score ξ h t i*u i = ξ*a+(2*ξ)⁻¹*b := by
    unfold a b
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold score; ring
  calc
    _ = κ*(2*a*b) := by unfold a b; ring
    _ ≤ κ*(∑ i, score ξ h t i*u i)^2 := by
      rw [expand]
      exact mul_le_mul_of_nonneg_left
        (sub_nonneg.mp ((completed_square hx a b).symm ▸ sq_nonneg _)) hk
    _ ≤ _ := (mul_le_mul_of_nonneg_left (cauchy hd hg u (score ξ h t)) hk).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc pos)

theorem reserve (hx : 0 < ξ) (hk : 0 ≤ κ) (hd : ∀ i, 0 < D i) (hg : ∀ i, 0 < γ i)
    (hc : κ * (∑ i, γ i * (score ξ h t i)^2 / D i) ≤ ρ) (Λ u : ι → ℝ) :
    (∑ i, (Λ i+(1-ρ)*D i)*u i^2/γ i) ≤
      (∑ i, (Λ i+D i)*u i^2/γ i) - 2*κ*(∑ i, h i*u i)*(∑ i, t i*u i) := by
  have step : (∑ i, (Λ i+(1-ρ)*D i)*u i^2/γ i) =
      (∑ i, (Λ i+D i)*u i^2/γ i) - ρ*(∑ i, D i*u i^2/γ i) := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [step]
  exact sub_le_sub_left (loss hx hk hd hg hc u) _

theorem fixed_reserve (hk : 0 ≤ κ) (hd : ∀ i, 0 < D i) (hg : ∀ i, 0 < γ i)
    (hc : κ * (∑ i, γ i * (major h t i)^2 / D i) ≤ ρ) (Λ u : ι → ℝ) :
    (∑ i, (Λ i+(1-ρ)*D i)*u i^2/γ i) ≤
      (∑ i, (Λ i+D i)*u i^2/γ i) - 2*κ*(∑ i, h i*u i)*(∑ i, t i*u i) := by
  have eq : score (5/8) h t = major h t := by
    funext i
    unfold score major
    norm_num
  rw [← eq] at hc
  exact reserve (by norm_num) hk hd hg hc Λ u

#print axioms reserve
#print axioms fixed_reserve
end WitsExt.Curvature


namespace AppendixE.Rank
open Finset
variable {ι : Type*} [Fintype ι] {κ ρ : ℝ} {D γ h t : ι → ℝ}

theorem loss (hk : 0 ≤ κ) (hd : ∀ i, 0 < D i) (hg : ∀ i, 0 < γ i)
    (hc : κ * (∑ i, γ i * (major h t i)^2 / D i) ≤ ρ) (u : ι → ℝ) :
    2*κ*(∑ i, h i*u i)*(∑ i, t i*u i) ≤ ρ * ∑ i, D i*u i^2/γ i :=
  by
    have eq : WitsExt.Curvature.score (5/8) h t = major h t := by
      funext i
      norm_num [WitsExt.Curvature.score, major]
    rw [← eq] at hc
    exact WitsExt.Curvature.loss (by norm_num) hk hd hg hc u

theorem reserve (hk : 0 ≤ κ) (hd : ∀ i, 0 < D i) (hg : ∀ i, 0 < γ i)
    (hc : κ * (∑ i, γ i * (major h t i)^2 / D i) ≤ ρ) (Λ u : ι → ℝ) :
    (∑ i, (Λ i+(1-ρ)*D i)*u i^2/γ i) ≤
      (∑ i, (Λ i+D i)*u i^2/γ i) - 2*κ*(∑ i, h i*u i)*(∑ i, t i*u i) :=
  WitsExt.Curvature.fixed_reserve hk hd hg hc Λ u

#print axioms reserve
end AppendixE.Rank
