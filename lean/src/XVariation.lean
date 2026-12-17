import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

/-! Appendix E.5. Only the derivatives at the reference and predicted points are needed.
Using derivatives within the feasible set allows reference points on its boundary. -/
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace WitsExt.Variation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {s : Set H} {a h x : H}

omit [CompleteSpace H] in
/-- Restrict to a feasible chord. The gap between the chord and the function has
a minimum at the first endpoint, even on a lower dimensional feasible set. -/
theorem support {f : H → ℝ} {d : H →L[ℝ] ℝ} (hf : ConvexOn ℝ s f)
    (hd : HasFDerivWithinAt f d s a) (ha : a ∈ s) (hx : x ∈ s) :
    d (x-a) ≤ f x - f a := by
  have hline := hd.comp_hasDerivWithinAt_of_eq (0:ℝ) AffineMap.hasDerivWithinAt_lineMap
    (hf.1.mapsTo_lineMap ha hx) (by simp)
  have chord : HasDerivWithinAt (AffineMap.lineMap (f a) (f x) : ℝ → ℝ)
      (f x - f a) (Icc (0:ℝ) 1) 0 := AffineMap.hasDerivWithinAt_lineMap
  have hmin : IsMinOn ((AffineMap.lineMap (f a) (f x) : ℝ → ℝ) -
      f ∘ (AffineMap.lineMap a x : ℝ → H)) (Icc (0:ℝ) 1) 0 := by
    rw [isMinOn_iff]
    intro t ht
    simp only [Pi.sub_apply, Function.comp_apply, AffineMap.lineMap_apply_zero, sub_self, sub_nonneg]
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    exact hf.2 ha hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have ht : (1:ℝ)-0 ∈ posTangentConeAt (Icc (0:ℝ) 1) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (𝕜:=ℝ) (0:ℝ) 1).segment_subset (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one))
  have hn := hmin.localize.hasFDerivWithinAt_nonneg (chord.sub hline).hasFDerivWithinAt ht
  simpa [sub_nonneg] using hn

/-- Bregman divergence with a specified gradient at the second point. -/
def divergence (Φ : H → ℝ) (x y dy : H) : ℝ :=
  Φ x - Φ y - ⟪dy, x-y⟫

def model (Φ : H → ℝ) (a g p x : H) : ℝ :=
  ⟪g, x-a⟫ + divergence Φ x a p

theorem nonneg {Φ : H → ℝ} {p : H} (hc : ConvexOn ℝ s Φ)
    (hp : HasGradientWithinAt Φ p s a) (ha : a ∈ s) (hx : x ∈ s) :
    0 ≤ divergence Φ x a p := by
  exact sub_nonneg.mpr (support hc hp.hasFDerivWithinAt ha hx)

/-- E.5, first display. The inequality itself only needs convexity of J − Φ.
Convexity of Φ separately ensures the remaining divergence is nonnegative. -/
theorem remainder {J Φ : H → ℝ} {g p q : H}
    (hc : ConvexOn ℝ s (J - Φ)) (ha : a ∈ s) (hh : h ∈ s) (hx : x ∈ s)
    (hg : HasGradientWithinAt J g s a) (hp : HasGradientWithinAt Φ p s a)
    (hq : HasGradientWithinAt Φ q s h) (hm : IsMinOn (model Φ a g p) s h) :
    J a + model Φ a g p h + divergence Φ x h q ≤ J x := by
  have h₁ := support hc (hg.hasFDerivWithinAt.sub hp.hasFDerivWithinAt) ha hx
  let l := InnerProductSpace.toDual ℝ H
  have line (v : H) : HasFDerivWithinAt (fun y => ⟪v, y-a⟫) (l v) s h := by
    simpa only [inner_sub_right, l, InnerProductSpace.toDual_apply_apply] using
      (((l v).hasFDerivAt (x:=h)).hasFDerivWithinAt (s:=s)).sub_const ((l v) a)
  have hl : HasFDerivWithinAt (model Φ a g p) (l g + (l q - l p)) s h :=
    (line g).fun_add ((hq.hasFDerivWithinAt.sub_const (Φ a)).fun_sub (line p))
  have h₂ := hm.localize.hasFDerivWithinAt_nonneg hl
    (sub_mem_posTangentConeAt_of_segment_subset (hc.1.segment_subset hh hx))
  simp only [Pi.sub_apply, sub_apply, add_apply,
    l, InnerProductSpace.toDual_apply_apply, inner_sub_right] at h₁ h₂
  unfold model divergence
  simp only [inner_sub_right]
  linarith only [h₁,h₂]

omit [CompleteSpace H] in
/-- Equation (common-prediction). The identity also holds for signed weights. -/
theorem common_prediction {ι : Type*} [Fintype ι] (Φ : H → ℝ)
    (w : ι → ℝ) (y p : ι → H) (x z q : H) (hq : (∑ i, w i) • q = ∑ i, w i • p i) :
    ∑ i, w i * divergence Φ x (y i) (p i) =
      (∑ i, w i) * divergence Φ x z q + ∑ i, w i * divergence Φ z (y i) (p i) := by
  have hinner := congrArg (fun v => ⟪v,x-z⟫) hq
  simp only [sum_inner, real_inner_smul_left] at hinner
  unfold divergence
  rw [mul_sub, hinner, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_sub_right]
  ring

#print axioms remainder
#print axioms common_prediction
end WitsExt.Variation
