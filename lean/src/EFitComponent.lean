import EFitCones
import EFitRisk
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The dual Gaussian transfer for the actual pair, including completion
of the square after tilting. -/
noncomputable section
namespace AppendixE.Fit.Pair
open MeasureTheory Filter Topology Real AppendixA Mixture
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable (P : Pair)
def L := log (P.m/P.n)
def slope := P.L/P.d
def psi (y : ℝ) := P.d*(y-P.d/2)-P.L
def center (B : ℝ) := P.d/2+B*P.slope
def scale := exp (-(P.d/2)^2/2-P.L/2)

theorem odds_exp (y : ℝ) : P.root y = exp (P.psi y/2) := by
  have h : exp (-P.L/2) = √P.n/√P.m := by
    have h₁ : (exp (-P.L/2))^2 = (√P.n/√P.m)^2 := by
      rw [←exp_nat_mul,show ((2:ℕ):ℝ)*(-P.L/2) = -P.L by norm_num;ring,
        exp_neg,L,exp_log (div_pos P.pm P.pn),inv_div,div_pow,sq_sqrt P.pn.le,sq_sqrt P.pm.le]
    have h₂ : 0 < √P.n/√P.m := div_pos (sqrt_pos.mpr P.pn) (sqrt_pos.mpr P.pm)
    nlinarith [exp_pos (-P.L/2)]
  rw [root,←h,←exp_add,psi,show -P.L/2 + P.d*(y-P.d/2)/2 =
    (P.d*(y-P.d/2)-P.L)/2 by ring]

theorem kernel_eq (y : ℝ) : phi y*P.r y = P.scale * (K (P.psi y) * phi (y-P.d/2)) := by
  have hk : K (P.psi y) = P.root y/(1+P.root y^2) := by
    rw [K,cosh_eq,exp_neg,←P.odds_exp]
    have hp := P.root_pos y
    field_simp
    ring
  have hz : phi y*P.root y = P.scale*phi (y-P.d/2) := by
    rw [P.odds_exp,scale,phi,phi,div_mul_eq_mul_div,←mul_div_assoc,←exp_add,←exp_add,psi]
    congr 2
    ring
  rw [P.r_root,hk]
  calc
    _ = (phi y*P.root y)*(P.root y/(1+P.root y^2)) := by ring
    _ = _ := by rw [hz];ring

private theorem algebra (q B h s z : ℝ) (h₁ : (1+q)*B=q) (h₂ : (1+q)*h^2=1) :
    q*(B*s+h*z-s)^2+(B*s+h*z)^2 = B*s^2+z^2 := by
  linarith only [congrArg (fun x => x*((B-1)*s^2+2*s*h*z)) h₁,
    congrArg (fun x => x*z^2) h₂]

theorem tilted (u : ℝ) (hu : 0 ≤ u) (F : ℝ → ℝ)
    (hs : ∀ B : ℝ, 0 ≤ B → B < 1 →
      0 ≤ ∫ z, phi z * F (P.center B+√(1-B)*z)) :
    0 ≤ ∫ y, exp (-u*P.psi y^2)*(phi (y-P.d/2)*F y) := by
  let q := 2*u*P.d^2
  let B := q/(1+q)
  have hq : 0 ≤ q := by unfold q; positivity
  have hv : 0 ≤ B := by unfold B;positivity
  have hB : B < 1 := (div_lt_one (by positivity : 0 < 1+q)).mpr (by linarith)
  let h := √(1-B)
  have hp : 0 < h := sqrt_pos.mpr (sub_pos.mpr hB)
  have h₁ : (1+q)*B=q := mul_div_cancel₀ _ (by positivity)
  have h₂ : (1+q)*h^2=1 := by unfold h;rw [sq_sqrt (sub_nonneg.mpr hB.le)];linarith only [h₁]
  let G (y : ℝ) := exp (-u*P.psi y^2)*(phi (y-P.d/2)*F y)
  have he (z : ℝ) : G (P.center B+h*z) =
      exp (-B*P.slope^2/2)*(phi z*F (P.center B+h*z)) := by
    have hh := algebra q B h P.slope z h₁ h₂
    have hl : P.d*P.slope = P.L := mul_div_cancel₀ _ P.pd.ne'
    have hd : P.psi (P.center B+h*z) = P.d*(B*P.slope+h*z-P.slope) := by
      unfold psi center
      linarith only [hl]
    have hg : -u*P.psi (P.center B+h*z)^2 + -(P.center B+h*z-P.d/2)^2/2 =
        -B*P.slope^2/2 + -z^2/2 := by
      rw [hd];unfold center;unfold q at hh;linarith only [hh]
    unfold G phi
    rw [←mul_assoc,←mul_assoc (exp (-B*P.slope^2/2)),←mul_div_assoc,←mul_div_assoc,
        ←exp_add,←exp_add,hg]
  have hi : 0 ≤ ∫ z, G (P.center B+h*z) := by
    simp_rw [he,integral_const_mul]
    exact mul_nonneg (exp_pos _).le (hs B hv hB)
  have ht := Measure.integral_comp_mul_left (fun y => G (P.center B+y)) h
  rw [integral_add_left_eq_self,smul_eq_mul] at ht
  exact nonneg_of_mul_nonneg_right (ht ▸ hi) (by positivity : 0 < |h⁻¹|)

theorem components (F : ℝ → ℝ) (hf : Measurable F)
    (hi : Integrable (fun y => phi (y-P.d/2)*F y) volume)
    (hs : ∀ B : ℝ, 0 ≤ B → B < 1 →
      0 ≤ ∫ z, phi z * F (P.center B+√(1-B)*z)) :
    0 ≤ ∫ y, phi y*P.r y*F y := by
  have hh : Test P.psi (fun y => phi (y-P.d/2)*F y) := fun u hu => P.tilted u hu F hs
  have ht := transfer (by unfold psi;fun_prop) (by unfold phi;fun_prop) hi hh 1
  simp only [pow_one] at ht
  have he (y : ℝ) : phi y*P.r y*F y = P.scale*(K (P.psi y)*(phi (y-P.d/2)*F y)) := by
    rw [P.kernel_eq];ring
  simp_rw [he,integral_const_mul]
  exact mul_nonneg (exp_pos _).le ht

#print axioms components
end AppendixE.Fit.Pair
