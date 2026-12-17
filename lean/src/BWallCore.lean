import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Appendix B. Subtract an affine target first. A single tangent controls
    a whole interval, even when its initial part is concave. -/
open Set Real
namespace AppendixB.Wall
noncomputable section
set_option maxHeartbeats 1000000

def gap (a u v x : ℝ) := x^2 * exp (-(a*x^2)) - (u+v*x)
def speed (a v x : ℝ) := 2*x*(1-a*x^2)*exp (-(a*x^2))-v
def bend (a x : ℝ) := 2*exp (-(a*x^2))*(1-5*(a*x^2)+2*(a*x^2)^2)

theorem first (a u v x : ℝ) :
    HasDerivAt (gap a u v) (speed a v x) x := by
  have t := hasDerivAt_id' x
  have e := (((t.pow 2).const_mul a).neg).exp
  exact (((t.pow 2).mul e).sub ((t.const_mul v).const_add u)).congr_deriv
    (by simp only [speed,Pi.neg_apply,Pi.pow_apply]; ring)

theorem second (a v x : ℝ) :
    HasDerivAt (speed a v) (bend a x) x := by
  have t := hasDerivAt_id' x
  have e := (((t.pow 2).const_mul a).neg).exp
  exact ((((t.const_mul 2).mul (((t.pow 2).const_mul a).const_sub 1)).mul e).sub_const v).congr_deriv
    (by simp only [bend,Pi.neg_apply,Pi.pow_apply,Pi.mul_apply]; ring)

theorem tangent {f : ℝ → ℝ} {l s p r g x : ℝ}
    (hs : s ∈ Icc l r) (hp : p ∈ Icc s r) (hx : x ∈ Icc l r)
    (hc : ConcaveOn ℝ (Icc l s) f) (hv : ConvexOn ℝ (Icc s r) f)
    (hd : HasDerivAt f g p)
    (hl : 0 < f l) (t₀ : 0 < f p + g * (l-p)) (t₁ : 0 < f p + g * (r-p)) :
    0 < f x := by
  have pos : ∀ y ∈ Icc s r, 0 < f y := by
    intro y hy
    have line : 0 < f p + g * (y-p) := by
      rcases le_total 0 g with a|a
      · linarith [mul_le_mul_of_nonneg_left (hs.1.trans hy.1) a]
      · linarith [mul_le_mul_of_nonpos_left hy.2 a]
    rcases lt_trichotomy y p with e|e|e
    · have h := hv.slope_le_of_hasDerivAt hy hp e hd
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr e)] at h
      linarith
    · subst y; simpa using line
    · have h := hv.le_slope_of_hasDerivAt hp hy e hd
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr e)] at h
      linarith
  rcases le_total s x with e|e
  · exact pos x ⟨e,hx.2⟩
  exact lt_of_lt_of_le (lt_min hl (pos s ⟨le_rfl,hs.2⟩))
    (hc.min_le_of_mem_Icc ⟨le_rfl,hs.1⟩ ⟨hs.1,le_rfl⟩ ⟨hx.1,e⟩)

lemma shape (y : ℝ) : (√17)^2 = 17 ∧
    (4*y-5+√17)*(4*y-5-√17) = 8*(1-5*y+2*y^2) := by
  have h : (√17)^2 = 17 := sq_sqrt (by norm_num)
  exact ⟨h,by linarith⟩

theorem concave {a u v l s : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ l)
    (hl : 0.3 ≤ a*l^2)
    (low : s=l ∨ 4*(a*s^2)-5 ≤ √17) : ConcaveOn ℝ (Icc l s) (gap a u v) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := speed a v)
    (f'' := bend a) (convex_Icc _ _)
    (fun y _ => (first a u v y).continuousAt.continuousWithinAt)
    (fun y _ => (first a u v y).hasDerivWithinAt)
    (fun y _ => (second a v y).hasDerivWithinAt)
  intro y hy
  rw [interior_Icc] at hy
  have hy0 := h0.trans hy.1.le
  rcases low with e|e
  · linarith [hy.1,hy.2]
  unfold bend
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have hh := shape (a*y^2)
  have h := hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hy.1.le 2) ha)
  have h' : (4:ℝ) ≤ √17 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy.2.le 2) ha
  linarith only [hh.2,mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 4*(a*y^2)-5+√17 by linarith) (show 4*(a*y^2)-5-√17 ≤ 0 by linarith)]

theorem convex {a u v s r : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ s)
    (high : √17 ≤ 4*(a*s^2)-5) : ConvexOn ℝ (Icc s r) (gap a u v) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := speed a v)
    (f'' := bend a) (convex_Icc _ _)
    (fun y _ => (first a u v y).continuousAt.continuousWithinAt)
    (fun y _ => (first a u v y).hasDerivWithinAt)
    (fun y _ => (second a v y).hasDerivWithinAt)
  intro y hy
  have h : y ∈ Icc s r := interior_subset hy
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h.1 2) ha
  unfold bend
  apply mul_nonneg (by positivity)
  have hr := sqrt_nonneg (17:ℝ)
  linarith only [(shape (a*y^2)).2,mul_nonneg (show 0 ≤ 4*(a*y^2)-5+√17 by linarith)
    (show 0 ≤ 4*(a*y^2)-5-√17 by linarith)]

theorem wall {a u v l p r x : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ l) (h1 : 0.3 ≤ a*l^2)
    (hp : p ∈ Icc l r) (hx : x ∈ Icc l r) (high : 4.13 ≤ 4*(a*p^2)-5)
    (hl : 0 < gap a u v l)
    (t₀ : 0 < gap a u v p + speed a v p * (l-p))
    (t₁ : 0 < gap a u v p + speed a v p * (r-p)) :
    0 < gap a u v x := by
  have hs : ∃ s ∈ Icc l p, (s=l ∨ 4*(a*s^2)-5 ≤ √17) ∧ √17 ≤ 4*(a*s^2)-5 := by
    rcases le_total (√17) (4*(a*l^2)-5) with h|h
    · exact ⟨l,⟨le_rfl,hp.1⟩,Or.inl rfl,h⟩
    have hh : √17 ≤ 4.13 := by rw [Real.sqrt_le_iff]; norm_num
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc hp.1
      (show ContinuousOn (fun t => 4*(a*t^2)-5) (Icc l p) by fun_prop)
      (show √17 ∈ Icc (4*(a*l^2)-5) (4*(a*p^2)-5) from ⟨h,hh.trans high⟩)
    exact ⟨s,hs,Or.inr he.le,he.ge⟩
  obtain ⟨s,hs,hc,hv⟩ := hs
  exact tangent ⟨hs.1,hs.2.trans hp.2⟩ ⟨hs.2,hp.2⟩ hx (concave ha h0 h1 hc)
    (convex ha (h0.trans hs.1) hv) (first a u v p) hl t₀ t₁

theorem short {a u v l r x : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ l) (h1 : 0.3 ≤ a*l^2)
    (hx : x ∈ Icc l r) (low : 4*(a*r^2)-5 ≤ 4)
    (hl : 0 < gap a u v l) (hr : 0 < gap a u v r) : 0 < gap a u v x := by
  have h' : (4:ℝ) ≤ √17 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h : l ≤ r := hx.1.trans hx.2
  exact lt_of_lt_of_le (lt_min hl hr)
    ((concave ha h0 h1 (Or.inr (low.trans h'))).min_le_of_mem_Icc ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ hx)
#print axioms wall
end
end AppendixB.Wall
