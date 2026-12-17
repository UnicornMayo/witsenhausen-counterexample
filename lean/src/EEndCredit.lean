import EEndLate

/-! A direct comparison for the full exterior credit. Two exponential
times cubic primitives give a uniform affine minorant for every z ≥ 17
in the retained range. -/
noncomputable section
namespace AppendixE.End.Ref.Late
open MeasureTheory Real Set
set_option maxHeartbeats 2300000

def h₀ : ℝ := 2.6919
def lin (τ t : ℝ) := (h₀-t)*(1-t^2/50-1.038*τ*t/25)-0.02926*τ
def poly (τ t : ℝ) := -1.8562956+1.1513602*t-0.0222431*t^2-0.0240992*t^3+
  τ*(0.0522560+0.0141072*t-0.0500301*t^2)
def slope (τ t : ℝ) := 1.1513602-2*0.0222431*t-3*0.0240992*t^2+
  τ*(0.0141072-2*0.0500301*t)
def base (t : ℝ) := exp (-0.8299*t)
def approx (τ t : ℝ) := lin τ t*base t

theorem deriv (τ t : ℝ) :
    HasDerivAt (fun x => poly τ x*base x) ((slope τ t-0.8299*poly τ t)*base t) t := by
  have h := hasDerivAt_id' t
  have hp : HasDerivAt (poly τ) (slope τ t) t := by
    have h₁ := ((((h.const_mul 1.1513602).const_add (-1.8562956)).sub ((h.pow 2).const_mul 0.0222431)).sub
      ((h.pow 3).const_mul 0.0240992))
    have h₂ := (((h.const_mul 0.0141072).const_add 0.0522560).sub ((h.pow 2).const_mul 0.0500301))
    exact (h₁.add (h₂.const_mul τ)).congr_deriv (by unfold slope;ring)
  have he : HasDerivAt base (base t*(-0.8299)) t :=
    (h.const_mul (-0.8299)).exp.congr_deriv (by unfold base;ring)
  exact (hp.mul he).congr_deriv (by ring)

theorem subsolution {τ t : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    (slope τ t-0.8299*poly τ t)*base t ≤ approx τ t := by
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  unfold slope poly lin h₀
  linarith only [ht,hτ,sq_nonneg t,pow_nonneg ht 3,mul_nonneg hτ ht,mul_nonneg hτ (sq_nonneg t)]

theorem approx_cont (τ : ℝ) : Continuous (approx τ) := by unfold approx lin base;fun_prop

theorem integral_lower {τ : ℝ} (hτ : 0 ≤ τ) :
    0.4035-0.018*τ ≤ 0.21*∫ t in (0:ℝ)..h₀, approx τ t := by
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (by unfold h₀;norm_num : (0:ℝ) ≤ h₀)
    (fun y _ => (deriv τ y).continuousAt.continuousWithinAt)
    (fun y _ => (deriv τ y).hasDerivWithinAt)
    (approx_cont τ).integrableOn_Icc
    (fun _ hy => subsolution hy.1.le hτ)
  have h₁ : 0.1068 ≤ base h₀ := by
    have he : exp (0.8299*h₀) ≤ 9.35 := by
      apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial,h₀]
    unfold base
    rw [neg_mul,exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
    exact he.trans (by norm_num)
  have h₂ : base h₀ ≤ 0.11 := by
    unfold base
    apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial,h₀]
  rw [show base 0 = 1 by simp [base]] at h
  have h₃ := mul_le_mul_of_nonneg_left h₂ hτ
  unfold poly h₀ at h
  unfold h₀ at h₁ h₃ ⊢
  linarith only [h,h₁,h₃,hτ]

theorem radius_upper {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    R z ≤ 3.7475+0.038*(z-17) := by
  have ht : R 17 ≤ 3.7475 := by
    unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  have hv : R 26 ≤ 4.0895 := by
    unfold R;rw [←le_sub_iff_add_le',sqrt_le_left (by norm_num)];norm_num
  rcases hl.eq_or_lt with h|h
  · subst z;linarith
  rcases hu.eq_or_lt with h'|h'
  · subst z;linarith
  have hh := AppendixE.Ref.Rweak 17 26 (show 0 < (26-z)/9 by linarith)
    (show 0 < (z-17)/9 by linarith) (by ring)
  rw [show (26-z)/9*17+(z-17)/9*26 = z by ring] at hh
  simp_rw [←radius_eq] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ht (show 0 ≤ 26-z by linarith),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ z-17 by linarith)]

theorem comparison {q h τ t : ℝ} (hτ : 0 ≤ τ) (hq : q ≤ 20.7475+1.038*τ)
    (hh : h₀-0.02926*τ ≤ h) (ht : t ∈ Icc 0 h₀) :
    approx τ t*γ q ≤ max (h-t) 0*γ (q+t) := by
  let y := (q^2-(q+t)^2)/50+0.8299*t
  let b := 1-t^2/50-1.038*τ*t/25
  have hb : b ≤ exp y := by
    apply le_trans _ (add_one_le_exp y)
    unfold b y
    linarith only [mul_le_mul_of_nonneg_right hq ht.1]
  have hb₁ : b ≤ 1 := by unfold b;linarith only [sq_nonneg t,mul_nonneg hτ ht.1]
  have he : γ (q+t) = exp y*(base t*γ q) := by
    rw [gamma_ratio q (q+t),←mul_assoc]
    unfold y base
    rw [←exp_add]
    ring_nf
  rw [he,approx,mul_assoc,←mul_assoc (max _ _)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (exp_pos _).le (AppendixD.Force.gamma_pos _).le)
  change (h₀-t)*b - 0.02926*τ ≤ _
  rcases le_total 0 b with hb'|hb'
  · have h₁ : h₀-t ≤ max (h-t) 0+0.02926*τ := by linarith [le_max_left (h-t) (0:ℝ)]
    linarith only [mul_le_mul_of_nonneg_right h₁ hb',mul_le_mul_of_nonneg_left hb (le_max_right (h-t) 0),
      mul_le_mul_of_nonneg_left hb₁ hτ]
  exact le_trans (by linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hb',hτ] :
    (h₀-t)*b-0.02926*τ ≤ 0) (mul_nonneg (le_max_right _ _) (exp_pos _).le)

#print axioms integral_lower
end AppendixE.End.Ref.Late

namespace AppendixE.End.Ref.Late
open MeasureTheory Real Set
set_option maxHeartbeats 1900000

theorem trunc {q h : ℝ} (hp : 0 ≤ h) :
    (∫ t in (0:ℝ)..h₀, max (h-t) 0*γ (q+t)) ≤ ∫ t in (0:ℝ)..h, (h-t)*γ (q+t) := by
  let f (t : ℝ) := max (h-t) 0*γ (q+t)
  have hc : Continuous f := by
    have hγ := gammaCont
    unfold f;fun_prop
  have he : (∫ t in (0:ℝ)..h, f t) = ∫ t in (0:ℝ)..h, (h-t)*γ (q+t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp]
    intro t ht
    exact congrArg (fun x => x*γ (q+t)) (max_eq_left (sub_nonneg.mpr ht.2))
  rw [←he]
  change (∫ t in (0:ℝ)..h₀, f t) ≤ _
  rcases le_total h₀ h with hh|hh
  · exact intervalIntegral.integral_mono_interval le_rfl (by unfold h₀;norm_num)
      hh (.of_forall fun _ => mul_nonneg (le_max_right _ _) (AppendixD.Force.gamma_pos _).le)
      (hc.intervalIntegrable _ _)
  have hz : (∫ t in h..h₀, f t) = 0 := by
    apply Eq.trans (b:=(∫ _ in h..h₀, (0:ℝ)))
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le hh]
      intro t ht
      unfold f
      rw [max_eq_right (sub_nonpos.mpr ht.1),zero_mul]
    simp
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ h)
    (hc.intervalIntegrable _ _),hz,add_zero]

theorem credit17 {z : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) :
    γ (right z)*(0.4035-0.018*(z-17)) ≤ lateI z (right z) := by
  let q := right z
  let h := cap z q-q
  have hr := radius_upper hl hu
  have ht : 0 ≤ z-17 := by linarith
  have hq : q ≤ 20.7475+1.038*(z-17) := by unfold q right;linarith
  have hh : h₀-0.02926*(z-17) ≤ h := by unfold h₀ h cap Term.T q right;linarith
  have hp : 0 ≤ h := by unfold h₀ at hh;linarith
  have hγ := gammaCont
  have hc : Continuous (fun t => max (h-t) 0*γ (q+t)) := by fun_prop
  have hs := intervalIntegral.integral_mono_on (μ:=volume) (by unfold h₀;norm_num : 0 ≤ h₀)
    ((approx_cont (z-17)).intervalIntegrable _ _ |>.mul_const (γ q))
    (hc.intervalIntegrable _ _) (fun _ hx => comparison ht hq hh hx)
  rw [intervalIntegral.integral_mul_const] at hs
  have hf := hs.trans (trunc hp)
  have he : lateI z q = 0.21*∫ t in (0:ℝ)..h, (h-t)*γ (q+t) := by
    have hm := intervalIntegral.integral_comp_add_left (a:=0) (b:=h)
      (fun x => (cap z q-x)*γ x) q
    simp only [add_zero,show q+h = cap z q by unfold h; ring,
      show ∀ t, cap z q-(q+t)=h-t by intro t;unfold h;ring] at hm
    rw [lateI_eq,hm]
  change γ q*(0.4035-0.018*(z-17)) ≤ lateI z q
  rw [he]
  linarith only [hf,mul_le_mul_of_nonneg_left (integral_lower ht) (AppendixD.Force.gamma_pos q).le]

#print axioms credit17
end AppendixE.End.Ref.Late
