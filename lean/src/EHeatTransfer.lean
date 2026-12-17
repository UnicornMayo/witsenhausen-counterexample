import EHeatBound
import EHeatPlane
import Mathlib.Analysis.Real.Pi.Bounds

/-! Polynomial antiderivatives against the Gaussian convert the original
one-sided integrals to logistic moments of polynomials of one lower degree. -/
noncomputable section
namespace AppendixE.Laplace
open Real MeasureTheory Filter Set Topology AppendixA End.Heat
set_option maxHeartbeats 4400000
set_option maxRecDepth 9700

variable {P : ℝ → ℝ → ℝ} {s e k l d₀ d L W cap : ℝ}

structure Rate (s e k W cap : ℝ) : Prop where
  low : 0 ≤ s
  high : s < 1
  scale : 0 ≤ k
  cost : k*exp (-e)/√(2*π)*moment s ≤ W*cap

theorem rate {r : ℝ} (hs : 0 ≤ s) (hu : s < 1) (hk : 0 ≤ k) (hr : exp (-e) ≤ r)
    (hm : 0 ≤ moment s) (hc : k*r*0.399*moment s ≤ W*cap) : Rate s e k W cap := by
  have hp : 1/√(2*π) ≤ 0.399 := by
    have h : (1:ℝ)/0.399 ≤ √(2*π) :=
      le_sqrt_of_sq_le (by linarith only [Real.pi_gt_d4])
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by norm_num)).mp h
  refine ⟨hs,hu,hk,le_trans (mul_le_mul_of_nonneg_right ?_ hm) hc⟩
  rw [← mul_one_div]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hr hk) hp (by positivity)
    (mul_nonneg hk ((exp_pos _).le.trans hr))

theorem wFlat (d L : ℝ) : Fit.Flat (w d L) := by
  apply Fit.flat_phi.mono
  intro x
  rw [abs_of_pos (wpos _ _ _),w]
  exact div_le_self (phi_pos x).le (le_add_of_nonneg_right (exp_pos _).le)

theorem transfer {p : ℝ → ℝ} (h : Plane P d₀ l s e k) (hr : Rate s e k W cap)
    (hp : 0 < d) (hd : d₀ ≤ d) (hl : l ≤ L)
    (hi : Integrable (fun x => p x*w d L x) volume)
    (hm : Fit.Mod (P d)) (hv : ∀ x, HasDerivAt (P d) (x*P d x-p x) x) :
    d*(∫ y, p y*w d L y) ≤ W*cap := by
  have hh (x : ℝ) : HasDerivAt (fun y => -d*(w d L y * P d y))
      (-d*(score d L x*w d L x*P d x+w d L x*(x*P d x-p x))) x :=
    ((dw d L x).mul (hv x)).const_mul _
  have hH := ((hm _ (wFlat d L)).scale (-d)).vanish
  apply le_trans _ hr.cost
  rw [← integral_const_mul]
  apply integrate (L:=L) hr.low hr.high hp (by have := hr.scale;positivity) (hi.const_mul _) hh hH
  intro x
  have he := mul_le_mul_of_nonneg_right (scaled h hr.scale hr.low hd hl x)
    (show 0 ≤ d*q (cut d L x) by unfold q; positivity)
  have ht : d*(p x*w d L x) =
      -d*(score d L x*w d L x*P d x+w d L x*(x*P d x-p x))+
        d*P d x*phi x*(d*q (cut d L x)) := by
    unfold q cut score w ratio
    rw [neg_sub]
    field_simp
    ring
  rw [ht]
  unfold E cut
  unfold cut at he
  linarith only [he]

theorem alpha_cap (h : Plane A d₀ l s e k) (hr : Rate s e k 2 cap)
    (hp : 0 < d) (hd : d₀ ≤ d) (hl : l ≤ L) : alpha d L ≤ cap := by
  have hm : Fit.Mod (A d) :=
    (((Fit.Mod.const d).sub Fit.Mod.id).mul Fit.Mod.id).sub (Fit.Mod.const 3)
  have hv (x : ℝ) : HasDerivAt (A d) (x*A d x-p₂ d x) x := by
    refine ((((hasDerivAt_id' x).const_sub d).mul (hasDerivAt_id' x)).sub_const 3).congr_deriv ?_
    unfold A p₂;ring
  unfold alpha
  linarith only [transfer h hr hp hd hl (int₂ d L) hm hv]

theorem beta_cap (h : Plane B d₀ l s e k) (hr : Rate s e k 6 cap)
    (hp : 0 < d) (hd : d₀ ≤ d) (hl : l ≤ L) : beta d L ≤ cap := by
  have hm : Fit.Mod (B d) :=
    (Fit.Mod.id.mul ((((Fit.Mod.const d).sub Fit.Mod.id).mul Fit.Mod.id).sub
      (Fit.Mod.const 3))).sub (Fit.Mod.const d)
  have hv (x : ℝ) : HasDerivAt (B d) (x*B d x-p₃ d x) x := by
    have hy := hasDerivAt_id' x
    refine ((hy.mul (((hy.const_sub d).mul hy).sub_const 3)).sub_const d).congr_deriv ?_
    unfold B A p₃;simp only [Pi.mul_apply];ring
  unfold beta
  linarith only [transfer h hr hp hd hl (int₃ d L) hm hv]

#print axioms alpha_cap
#print axioms beta_cap
end AppendixE.Laplace
