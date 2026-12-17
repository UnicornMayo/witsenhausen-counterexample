import EFitBall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The leading tensor coefficient is the integral average in the two
angular variables. In particular, a positive coefficient gives an actual
positive value of the polynomial in the closed square. -/
noncomputable section
namespace AppendixE.Fit.Ball
open Real MeasureTheory Set Sign Cheb
set_option maxHeartbeats 2800000
set_option maxRecDepth 8500

def unit := Icc (-1:ℝ) 1
def value (a : Grid) (D x y : ℝ) := surface x y 0 a / D
def head (a : Grid) := (a.headD []).headD 0
def size (a : Grid) (D : ℝ) := (Exact.tailError a []:ℝ)/D

theorem basis_cont (i : ℕ) : Continuous (T i) := by
  unfold T;fun_prop

theorem row_cont (c : Z) (i : ℕ) : Continuous (fun x => series x i c) := by
  induction c generalizing i with
  | nil => simp only [series];exact continuous_const
  | cons a c ih =>
    simp only [series]
    exact (continuous_const.mul (basis_cont i)).add (ih _)

theorem first_cont (a : Grid) (i : ℕ) (y : ℝ) :
    Continuous (fun x => surface x y i a) := by
  induction a generalizing i with
  | nil => simp only [surface];exact continuous_const
  | cons c a ih =>
    simp only [surface]
    exact ((row_cont c 0).mul continuous_const).add (ih _)

theorem second_cont (a : Grid) (i : ℕ) (x : ℝ) :
    Continuous (fun y => surface x y i a) := by
  induction a generalizing i with
  | nil => simp only [surface];exact continuous_const
  | cons c a ih =>
    simp only [surface]
    exact (continuous_const.mul (basis_cont i)).add (ih _)

theorem mean_basis (i : ℕ) :
    (∫ t in (0:ℝ)..π, T (i+1) (cos t)) = 0 := by
  have h : (∫ t in (0:ℝ)..π, T (i+1) (cos t)) =
      ∫ t in (0:ℝ)..π, cos (↑(i+1:ℕ)*t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le pi_pos.le] at ht
    simp only [T,arccos_cos ht.1 ht.2]
  rw [h,intervalIntegral.integral_comp_mul_left cos (by positivity : (↑(i+1:ℕ):ℝ) ≠ 0),
    integral_cos,sin_nat_mul_pi,mul_zero,sin_zero,sub_self,smul_zero]

theorem mean_step (a : ℝ) {f : ℝ → ℝ} (hc : Continuous f) (i : ℕ) :
    (∫ t in (0:ℝ)..π, a*T (i+1) (cos t)+f (cos t)) =
      ∫ t in (0:ℝ)..π, f (cos t) := by
  have h : Continuous (fun t => a*T (i+1) (cos t)) :=
    continuous_const.mul ((basis_cont _).comp continuous_cos)
  have h' : Continuous (fun t => f (cos t)) := hc.comp continuous_cos
  rw [intervalIntegral.integral_add (h.intervalIntegrable _ _) (h'.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,mean_basis,mul_zero,zero_add]

theorem row_zero (c : Z) (i : ℕ) : (∫ t in (0:ℝ)..π, series (cos t) (i+1) c) = 0 := by
  induction c generalizing i with
  | nil => simp [series]
  | cons a c ih =>
    simp only [series]
    exact (mean_step _ (row_cont _ _) _).trans (ih _)

theorem matrix_zero (a : Grid) (i : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..π, surface x (cos t) (i+1) a) = 0 := by
  induction a generalizing i with
  | nil => simp [surface]
  | cons c a ih =>
    simp only [surface]
    exact (mean_step _ (second_cont _ _ _) _).trans (ih _)

theorem mean_const (a : ℝ) {f : ℝ → ℝ} (hc : Continuous f)
    (h : (∫ t in (0:ℝ)..π, f (cos t))=0) :
    (∫ t in (0:ℝ)..π, a+f (cos t)) = π*a := by
  have h' : Continuous (fun t => f (cos t)) := hc.comp continuous_cos
  rw [intervalIntegral.integral_add intervalIntegrable_const (h'.intervalIntegrable _ _),
    h,add_zero,intervalIntegral.integral_const,smul_eq_mul,sub_zero]

theorem row_mean (c : Z) :
    (∫ t in (0:ℝ)..π, series (cos t) 0 c) = π*(c.headD 0:ℝ) := by
  cases c with
  | nil => simp [series]
  | cons a c =>
    simp only [series,Cheb.zero,mul_one,List.headD_cons]
    exact mean_const _ (row_cont _ _) (row_zero c 0)

theorem matrix_mean (a : Grid) (x : ℝ) :
    (∫ t in (0:ℝ)..π, surface x (cos t) 0 a) = π*series x 0 (a.headD []) := by
  cases a with
  | nil => simp [surface,series]
  | cons c a =>
    simp only [surface,Cheb.zero,mul_one,List.headD_cons]
    exact mean_const _ (second_cont _ _ _) (matrix_zero a 0 x)

theorem point {f : ℝ → ℝ} (hc : Continuous f)
    (h : 0 < ∫ t in (0:ℝ)..π, f (cos t)) : ∃ x ∈ unit, 0 < f x := by
  by_contra! hn
  have h' : Continuous (fun t => f (cos t)) := hc.comp continuous_cos
  have hv := intervalIntegral.integral_mono_on pi_pos.le
    (h'.intervalIntegrable (μ:=volume) _ _) (intervalIntegrable_const (c:=(0:ℝ)))
    (fun t _ => hn (cos t) (abs_le.mp (abs_cos_le_one t)))
  simp only [intervalIntegral.integral_zero] at hv
  exact h.not_ge hv

theorem positive_point {a : Grid} {D : ℝ} (hc : 0 < head a) (hD : 0 < D) :
    ∃ x ∈ unit, ∃ y ∈ unit, 0 < value a D x y := by
  have hh : (0:ℝ)<((a.headD []).headD 0:ℝ) := by exact_mod_cast hc
  obtain ⟨x,hx,h₁⟩ := point (row_cont (a.headD []) 0) (by
    rw [row_mean];exact mul_pos pi_pos hh)
  obtain ⟨y,hy,h₂⟩ := point (second_cont a 0 x) (by
    rw [matrix_mean];exact mul_pos pi_pos h₁)
  exact ⟨x,hx,y,hy,div_pos h₂ hD⟩

theorem norm {D : ℝ} (hD : 0 < D) (a : Grid) (x y : ℝ) :
    |value a D x y| ≤ size a D := by
  have hh := Exact.tail_bound x y 0 a []
  rw [surface,sub_zero] at hh
  rw [value,abs_div,abs_of_pos hD]
  exact div_le_div_of_nonneg_right hh hD.le

#print axioms positive_point
#print axioms norm
end AppendixE.Fit.Ball
