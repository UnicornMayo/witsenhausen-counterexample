import AExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Projection of the switch predictor. An upper bound on the average
density from the reference point suffices, including clipped predictions. -/
noncomputable section
namespace AppendixE.End
open MeasureTheory Real Set
set_option maxHeartbeats 1400000

structure Cdf (G γ : ℝ → ℝ) : Prop where
  derivative (x : ℝ) : HasDerivAt G (γ x) x
  continuous : Continuous γ
  pos (x : ℝ) : 0 < γ x

variable {G γ : ℝ → ℝ}

def D (γ : ℝ → ℝ) (x h : ℝ) := ∫ y in h..x, (y-h)*γ y

def Initial (G : ℝ → ℝ) (a h C : ℝ) :=
  ∀ y ∈ uIcc a h, |G y-G a| ≤ C*|y-a|

def proj (l u a g r : ℝ) := max l (min u (a-g/r))

theorem Cdf.strict (h : Cdf G γ) : StrictMono G :=
  strictMono_of_deriv_pos fun x => by rw [(h.derivative x).deriv]; exact h.pos x

theorem Cdf.diffD (h : Cdf G γ) (a x : ℝ) : HasDerivAt (fun z => D γ z a) ((x-a)*γ x) x := by
  have hi : Continuous (fun y => (y-a)*γ y) := (continuous_id'.sub continuous_const).mul h.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable a x)
    hi.stronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt

theorem Cdf.addD (h : Cdf G γ) (a z x : ℝ) :
    D γ x a = D γ x z + D γ z a + (z-a)*(G x-G z) := by
  let f (u : ℝ) := D γ u a - D γ u z
  have hd (u : ℝ) : HasDerivAt f ((z-a)*γ u) u :=
    ((h.diffD a u).sub (h.diffD z u)).congr_deriv (by ring)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=z) (b:=x)
    (fun u _ => hd u) ((continuous_const.mul h.continuous).intervalIntegrable z x)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => h.derivative u) (h.continuous.intervalIntegrable _ _)] at hf
  have hz : D γ z z = 0 := by simp [D]
  unfold f at hf
  linarith only [hf,hz]

theorem Cdf.initial_debit (h : Cdf G γ) {a z C : ℝ} (hi : Initial G a z C) :
    (z-a)*(G z-G a)-D γ z a ≤ C*(z-a)^2/2 := by
  let f (x : ℝ) := (x-a)*(G x-G a)-D γ x a-C*(x-a)^2/2
  have h0 : f a = 0 := by simp [f,D]
  have hd (x : ℝ) : HasDerivAt f ((G x-G a)-C*(x-a)) x := by
    have ht := (hasDerivAt_id' x).sub_const a
    refine ((((ht.mul ((h.derivative x).sub_const (G a))).sub (h.diffD a x))).sub
      (((ht.pow 2).const_mul C).div_const 2)).congr_deriv ?_
    ring
  suffices f z ≤ f a by rw [h0] at this; unfold f at this; linarith
  rcases le_total a z with hz|hz
  · have ha : AntitoneOn f (Icc a z) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun y _ => (hd y).continuousAt.continuousWithinAt
      · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
      intro y hy
      have hmem : y ∈ Icc a z := interior_subset hy
      have hb := hi y (by rwa [uIcc_of_le hz])
      rw [abs_of_nonneg (sub_nonneg.mpr hmem.1)] at hb
      rw [(hd y).deriv]
      exact sub_nonpos.mpr ((le_abs_self _).trans hb)
    exact ha (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz
  have ha : MonotoneOn f (Icc z a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    intro y hy
    have hmem : y ∈ Icc z a := interior_subset hy
    have hb := hi y (by rwa [uIcc_of_ge hz])
    rw [abs_of_nonpos (sub_nonpos.mpr hmem.2)] at hb
    rw [(hd y).deriv]
    linarith only [(abs_le.mp hb).1]
  exact ha (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz

theorem proj_mem {l u a g r : ℝ} (h : l ≤ u) : proj l u a g r ∈ Icc l u :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem proj_sign {l u a g r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc l u) :
    0 ≤ (g+r*(proj l u a g r-a)) * (x-proj l u a g r) := by
  unfold proj
  rcases le_total (a-g/r) l with hl|hl
  · rw [max_eq_left ((min_le_right _ _).trans hl)]
    exact mul_nonneg (by
      have hg := (le_div_iff₀ hr).mp (show a-l ≤ g/r by linarith)
      linarith) (sub_nonneg.mpr hx.1)
  rcases le_total u (a-g/r) with hu|hu
  · rw [min_eq_left hu,max_eq_right (hx.1.trans hx.2)]
    exact mul_nonneg_of_nonpos_of_nonpos (by
      have hg := (div_le_iff₀ hr).mp (show g/r ≤ a-u by linarith)
      linarith) (sub_nonpos.mpr hx.2)
  rw [min_eq_right hu,max_eq_right hl,show g+r*(a-g/r-a) = 0 by field_simp; ring,zero_mul]

theorem Cdf.sign (h : Cdf G γ) {x z b : ℝ} (hs : 0 ≤ b*(x-z)) :
    0 ≤ b*(G x-G z) := by
  rcases lt_trichotomy x z with hx|hx|hx
  · exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonneg_left hs (sub_neg.mpr hx))
      (sub_nonpos.mpr (h.strict.monotone hx.le))
  · simp [hx]
  exact mul_nonneg (nonneg_of_mul_nonneg_left hs (sub_pos.mpr hx))
    (sub_nonneg.mpr (h.strict.monotone hx.le))

theorem gain_sign {a z b C : ℝ} (hs : 0 ≤ b*(a-z)) (hi : Initial G a z C) :
    C*b*(z-a) ≤ b*(G z-G a) := by
  have h := hi z right_mem_uIcc
  rcases lt_trichotomy a z with hx|hx|hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx.le)] at h
    have hb := nonpos_of_mul_nonneg_left hs (sub_neg.mpr hx)
    linarith only [mul_le_mul_of_nonpos_left (abs_le.mp h).2 hb]
  · simp [hx]
  rw [abs_of_nonpos (sub_nonpos.mpr hx.le)] at h
  have hb := nonneg_of_mul_nonneg_left hs (sub_pos.mpr hx)
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h).1 hb]

theorem Cdf.debit (h : Cdf G γ) {a x z l u r g C : ℝ} (hr : 0 < r)
    (ha : a ∈ Icc l u) (hx : x ∈ Icc l u) (hp : z = proj l u a g r)
    (hc : 0 ≤ C) (hi : Initial G a z C) :
    r*D γ x z - C*g^2/(2*r) ≤ g*(G x-G a) + r*D γ x a := by
  subst z
  let z := proj l u a g r
  have hh := h.sign (proj_sign (a:=a) (g:=g) hr hx)
  have hj := gain_sign (proj_sign (a:=a) (g:=g) hr ha) hi
  have hd := mul_le_mul_of_nonneg_left (h.initial_debit hi) hr.le
  have hk : 0 ≤ C*(g+r*(z-a))^2/(2*r) := by positivity
  have hl : C*(g+r*(z-a))^2/(2*r) = C*g^2/(2*r) + C*g*(z-a) + C*r*(z-a)^2/2 := by
    field_simp
    ring
  rw [hl] at hk
  rw [h.addD a z x]
  unfold z at *
  linarith only [hh,hj,hd,hk]

#print axioms Cdf.debit
end AppendixE.End
