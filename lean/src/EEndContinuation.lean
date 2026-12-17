import XContinueInstance
import EEndDebit

/-! Gaussian consequences of the reference field comparison in E.7.
These declarations preserve the original Gaussian hypotheses and conclusions. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes
open WitsExt.Continuation (gaussian cubic_bounds_numerical numerical numerical_actual)
set_option maxHeartbeats 1800000

theorem mirror (z : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂group (-z)) = ∫ x, f (-x) ∂group z :=
  gaussian.mirror z f

theorem neg_b (z : ℝ) : b (-z) = -b z :=
  gaussian.neg_b z

theorem neg_stiffness (z : ℝ) : stiffness (-z) = stiffness z :=
  gaussian.neg_stiffness z

theorem neg_v (z x : ℝ) : v (-z) (-x) = -v z x :=
  gaussian.neg_v z x

theorem neg_u (z : ℝ) : u (-z) = u z :=
  gaussian.neg_u z

theorem neg_w (z x : ℝ) : w (-z) (-x) = nominal (A (-z)) (-beta (-z)) (u z) (v z x) :=
  gaussian.neg_w z x

theorem even_H (z : ℝ) : H (-z) = H z := by
  unfold H
  rw [mirror]
  congr 1
  funext x
  unfold F
  rw [neg_neg,neg_neg,neg_v,neg_stiffness]
  ring

theorem int_nom (z a B : ℝ) :
    Integrable (fun x => nominal a B (u z) (v z x)) (group z) :=
  gaussian.int_nom z a B

theorem nom_bound (z a B : ℝ) (hv : (∫ x, v z x ∂group z) = 0) :
    (∫ x, nominal a B (u z) (v z x) ∂group z) ≤ M z*a+B*skew z := by
  -- The general estimate establishes centering internally.
  have _ := hv
  exact gaussian.nom_bound z a B

theorem H_bound {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 35) :
    H (N z) ≤ ctrl (N z) + M (N z)*(A (N z)+A (-N z)-0.16691) -
      (stiffness (N z)-0.012)*P (N z) :=
  gaussian.full_group (z := N z) (cubic_bounds_numerical hl hu)

#print axioms even_H
#print axioms H_bound

theorem site_certificate (z : ℝ) : H z = potential z + potential (-z) := by
  unfold potential
  rcases lt_trichotomy 0 z with h|h|h
  · rw [ite_eq_left h,ite_eq_right (by linarith : ¬0 < -z),ite_eq_left (by linarith : -z < 0),neg_neg,even_H]
    ring
  · subst z
    norm_num
  rw [ite_eq_right h.not_gt,ite_eq_left h,ite_eq_left (by linarith : 0 < -z)]
  ring

theorem terminal_integral (z : ℝ) :
    T z (terminalCorrection z) =
      ∫ x, 0.04*(x-z)^2-0.16691+A (-z) -
        0.0016*(x-b z)^2/(1.04+alpha (-z)) ∂group z := by
  have hi : Integrable (fun x => -(0.0016*(x-b z)^2 / (1.04 + alpha (-z)))) (group z) :=
    int_group z (by fun_prop)
  exact gaussian.terminal_integral z hi

theorem H_weak {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 35) :
    H (N z) ≤ ctrl (N z)+M (N z)*(A (N z)+A (-N z)-0.16691) := by
  have h := cubic_bounds_numerical hl hu
  exact (H_bound hl hu).trans (sub_le_self _ (mul_nonneg
    (sub_nonneg.mpr h.upper) (integral_nonneg (fun _ => sq_nonneg _))))

/-- E.7 with any nonpositive terminal correction and any absent-side debit. -/
theorem reference_continuation {z c : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 26)
    (hc : c ≤ 0) (ε : ℝ) :
    -U z c ε ≤ continuationBound z ε :=
  numerical hl hu hc ε

theorem actual_reference {z : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 26) (ε : ℝ) :
    -(potential z + (∫ x, δ z x ∂group z) - ε - 0.16691*tail (right z)) ≤
      continuationBound z ε :=
  numerical_actual hl hu ε

#print axioms site_certificate
#print axioms terminal_integral
#print axioms reference_continuation
#print axioms actual_reference
end AppendixE.End.Ref
end

/-! Debit of a strip and integrated change of any continuous function.
The penalty bound only needs average density on initial subintervals. -/
noncomputable section
namespace AppendixE.End
open MeasureTheory Real Set
set_option maxHeartbeats 1550000

variable {G γ : ℝ → ℝ}

theorem Cdf.initial_of_bound (h : Cdf G γ) {a x p : ℝ}
    (hp : ∀ y ∈ uIcc a x, γ y ≤ p) : Initial G a x p := by
  intro y hy
  rcases le_total a y with ha|ha
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.strict.monotone ha)),abs_of_nonneg (sub_nonneg.mpr ha)]
    have hs := uIcc_subset_uIcc_left hy
    rw [uIcc_of_le ha] at hs
    have ht := intervalIntegral.integral_mono_on (μ:=volume) ha (h.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun t ht => hp t (hs ht))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h.derivative t)
      (h.continuous.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul] at ht
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr (h.strict.monotone ha)),abs_of_nonpos (sub_nonpos.mpr ha)]
  have hs := uIcc_subset_uIcc_left hy
  rw [uIcc_of_ge ha] at hs
  have ht := intervalIntegral.integral_mono_on (μ:=volume) ha (h.continuous.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun t ht => hp t (hs ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h.derivative t)
    (h.continuous.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul] at ht
  linarith

theorem Cdf.debit_floor (h : Cdf G γ) {a x p : ℝ}
    (hi : Initial G a x p) :
    (G x-G a)^2 ≤ 2*p*D γ x a := by
  let f (t : ℝ) := 2*p*D γ t a-(G t-G a)^2
  have df (t : ℝ) : HasDerivAt f (2*γ t*(p*(t-a)-(G t-G a))) t := by
    refine (((h.diffD a t).const_mul (2*p)).sub (((h.derivative t).sub_const (G a)).pow 2)).congr_deriv ?_
    ring
  have h0 : f a = 0 := by simp [f,D]
  suffices f a ≤ f x by rw [h0] at this;exact sub_nonneg.mp this
  rcases le_total a x with hx|hx
  · have hm : MonotoneOn f (Icc a x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun y _ => (df y).continuousAt.continuousWithinAt
      · exact fun y _ => (df y).differentiableAt.differentiableWithinAt
      intro y hy
      have hs : y ∈ Icc a x := interior_subset hy
      have hu := hi y (by rwa [uIcc_of_le hx])
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hu
      rw [(df y).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) (h.pos _).le) (sub_nonneg.mpr ((abs_le.mp hu).2))
    exact hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have hm : AntitoneOn f (Icc x a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun y _ => (df y).continuousAt.continuousWithinAt
    · exact fun y _ => (df y).differentiableAt.differentiableWithinAt
    intro y hy
    have hs : y ∈ Icc x a := interior_subset hy
    have hu := hi y (by rwa [uIcc_of_ge hx])
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2)] at hu
    rw [(df y).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (h.pos _).le)
      (by linarith only [(abs_le.mp hu).1])
  exact hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

def residual (γ f : ℝ → ℝ) (a x : ℝ) := ∫ y in a..x, f y*γ y

theorem Cdf.residual_right (h : Cdf G γ) {f : ℝ → ℝ} (hf : Continuous f) {a x F : ℝ}
    (ha : a ≤ x) (hb : ∀ t ∈ Icc a x, |f t| ≤ F) :
    |residual γ f a x| ≤ F*(G x-G a) := by
  have h₁ : IntervalIntegrable (fun y => f y*γ y) volume a x :=
    (hf.mul h.continuous).intervalIntegrable _ _
  have h₂ (c : ℝ) : IntervalIntegrable (fun y => c*γ y) volume a x :=
    (continuous_const.mul h.continuous).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on ha (h₂ (-F)) h₁
    (fun t ht => mul_le_mul_of_nonneg_right (abs_le.mp (hb t ht)).1 (h.pos t).le)
  have hi := intervalIntegral.integral_mono_on ha h₁ (h₂ F)
    (fun t ht => mul_le_mul_of_nonneg_right (abs_le.mp (hb t ht)).2 (h.pos t).le)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h.derivative t) (h.continuous.intervalIntegrable _ _)] at hh hi
  rw [neg_mul] at hh
  exact abs_le.mpr ⟨hh,hi⟩

theorem Cdf.residual_le (h : Cdf G γ) {f : ℝ → ℝ} (hf : Continuous f) {a x F : ℝ}
    (hb : ∀ t ∈ uIcc a x, |f t| ≤ F) :
    |residual γ f a x| ≤ F*|G x-G a| := by
  rcases le_total a x with ha|ha
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.strict.monotone ha))]
    rw [uIcc_of_le ha] at hb
    exact h.residual_right hf ha hb
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h.strict.monotone ha))]
  rw [uIcc_of_ge ha] at hb
  rw [residual,intervalIntegral.integral_symm,abs_neg]
  exact h.residual_right hf ha hb

/-- The strip estimate is separated from the geometric density and predictor bounds. -/
def Strip (G f : ℝ → ℝ) (m a x : ℝ) :=
  ∃ p F : ℝ, 0 < p ∧ Initial G a x p ∧ (∀ y ∈ uIcc a x, |f y| ≤ F) ∧ F^2*p ≤ 0.00033*m

theorem Cdf.strip (h : Cdf G γ) {f : ℝ → ℝ} (hf : Continuous f) {m a x : ℝ}
    (hs : Strip G f m a x) :
    0 ≤ D γ x a ∧ (residual γ f a x)^2 ≤ 0.00066*m*D γ x a := by
  obtain ⟨p,F,hp,hi,hb,hm⟩ := hs
  have hd := h.debit_floor hi
  have hd' : 0 ≤ D γ x a := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hd) (by positivity)
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h.residual_le hf hb) 2
  rw [sq_abs,mul_pow,sq_abs] at hh
  refine ⟨hd',hh.trans ((mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans ?_)⟩
  linarith only [mul_le_mul_of_nonneg_right hm hd']

theorem Cdf.site_mismatch (h : Cdf G γ) {f : ℝ → ℝ} (hf : Continuous f)
    {m a b p q η : ℝ} (hm : 0 < m) (hη : 0 ≤ η) (hη' : η ≤ 1.76)
    (ha : Strip G f m a p) (hb : Strip G f m b q) (hz : residual γ f a b = 0) :
    2*m*η*(residual γ f p q/m)^2 ≤ 0.005*(D γ q b+D γ p a) := by
  obtain ⟨h₁,h₂⟩ := h.strip hf ha
  obtain ⟨h₃,h₄⟩ := h.strip hf hb
  have hc : Continuous (fun x => f x*γ x) := hf.mul h.continuous
  have hs (x y z : ℝ) : residual γ f x y + residual γ f y z = residual γ f x z :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have he : residual γ f p q = residual γ f b q - residual γ f a p := by
    linarith only [hz,hs a b q,hs a p q]
  have ht : (residual γ f p q)^2 ≤ 0.00132*m*(D γ q b+D γ p a) := by
    rw [he]
    linarith only [h₂,h₄,sq_nonneg (residual γ f b q+residual γ f a p)]
  have hh : 0 ≤ D γ q b+D γ p a := add_nonneg h₃ h₁
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hk : 2*η*0.00132 ≤ 0.005 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg m) hh)]

#print axioms Cdf.site_mismatch
end AppendixE.End
end
