import XMotion

noncomputable section
namespace WitsExt.Motion
open Set AppendixE.End
set_option maxHeartbeats 1100000
variable {G γ : ℝ → ℝ} {l u : ℝ}

theorem scaled_convex (h : Cdf G γ) {r : ℝ} (hr : 0 ≤ r) (hl : l ≤ u) :
    ConvexOn ℝ (Icc (G l) (G u)) (scaled G γ r) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ Icc (G l) (G u) := (convex_Icc (𝕜:=ℝ) _ _) hx hy ha hb hab
  have mass {t : ℝ} (ht : t ∈ Icc (G l) (G u)) : G (quantile G t) = t :=
    (h.has_mass (a:=l) (b:=u) (by rwa [uIcc_of_le (h.strict.monotone hl)])).1
  have lower {t : ℝ} (ht : t ∈ Icc (G l) (G u)) :
      0 ≤ scaled G γ r t - scaled G γ r z - (r*quantile G z)*(t-z) := by
    have hh := scaled_div_eq h r (quantile G t) (quantile G z)
    rw [mass ht,mass hz,Variation.divergence,Real.inner_apply] at hh
    rw [hh]
    exact mul_nonneg hr (D_nonneg h _ _)
  change scaled G γ r z ≤ a * scaled G γ r x + b * scaled G γ r y
  have hz' : a*(x-z)+b*(y-z) = 0 := by
    have hz'' : a*x+b*y = z := rfl
    rw [mul_sub, mul_sub]
    linarith only [hz'',congrArg (fun q => q*z) hab]
  linarith only [mul_nonneg ha (lower hx),mul_nonneg hb (lower hy),
    congrArg (fun q => q*scaled G γ r z) hab,congrArg (fun q => r*quantile G z*q) hz']


variable {ι : Type*} [Fintype ι]

def boxPotential (G γ : ℝ → ℝ) (w : ι → ℝ) (m : ι → ℝ) : ℝ :=
  ∑ i, scaled G γ (w i) (m i)

variable {a b g r z C lo hi : ι → ℝ} {J : (ι → ℝ) → ℝ}
  {s : Set (ι → ℝ)} {d : (ι → ℝ) →L[ℝ] ℝ}

/-- The box comparison needs convexity only after subtracting the coordinate
potentials, and only the derivative of J at the reference. -/
theorem support_box (h : Cdf G γ)
    (hc : ConvexOn ℝ s (J - boxPotential G γ r))
    (ha : G ∘ a ∈ s) (hb : G ∘ b ∈ s)
    (hj : HasFDerivAt J d (G ∘ a)) (hg : ∀ v, d v = ∑ i, g i * v i) :
    J (G ∘ a) + (∑ i, (g i*(G (b i)-G (a i)) + r i*D γ (b i) (a i))) ≤
      J (G ∘ b) := by
  let A := G ∘ a
  let B := G ∘ b
  let L : ℝ →ᵃ[ℝ] (ι → ℝ) := AffineMap.lineMap A B
  have h0 : L 0 = A := AffineMap.lineMap_apply_zero _ _
  have h1 : L 1 = B := AffineMap.lineMap_apply_one _ _
  have hl : HasDerivAt L (B-A) 0 := AffineMap.hasDerivAt_lineMap
  have hm : HasFDerivAt J d (L 0) := by rw [h0]; exact hj
  have hd : HasDerivAt (fun t => boxPotential G γ r (L t))
      (∑ i, (r i*a i)*(B-A) i) 0 := by
    unfold boxPotential
    apply HasDerivAt.fun_sum
    intro i _
    have hh : HasDerivAt (scaled G γ (r i)) (r i * a i) (L 0 i) := by
      rw [h0]
      exact (scaled_gradient h (r i) (a i)).hasDerivAt'
    have tmp := hh.comp 0 (hasDerivAt_pi.mp hl i)
    exact tmp
  have hδ : HasDerivAt ((J - boxPotential G γ r) ∘ L)
      (d (B-A) - ∑ i, (r i*a i)*(B-A) i) 0 :=
    (hm.comp_hasDerivAt 0 hl).sub hd
  have hm0 : (0:ℝ) ∈ L ⁻¹' s := by rw [mem_preimage,h0]; exact ha
  have hm1 : (1:ℝ) ∈ L ⁻¹' s := by rw [mem_preimage,h1]; exact hb
  have hs := Variation.support (hc.comp_affineMap L)
    hδ.hasFDerivAt.hasFDerivWithinAt hm0 hm1
  simp only [sub_zero, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    Function.comp_apply, h0, h1, Pi.sub_apply, hg, boxPotential] at hs
  have he : (∑ i, (g i*(G (b i)-G (a i)) + r i*D γ (b i) (a i))) =
      (∑ i, g i*(B i-A i)) + ((∑ i, scaled G γ (r i) (B i)) -
      (∑ i, scaled G γ (r i) (A i)) - ∑ i, r i*a i*(B i-A i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←scaled_div_eq h,Variation.divergence,Real.inner_apply]
    rfl
  rw [he]
  change J A + _ ≤ J B
  linarith only [hs]


/-- First-order switch displacement on an arbitrary finite product.
The convex comparison domain can be smaller than the switch box. -/
theorem cut_motion_of_convex_sub (h : Cdf G γ)
    (hconv : ConvexOn ℝ s (J - boxPotential G γ r))
    (ha' : G ∘ a ∈ s) (hb' : G ∘ b ∈ s)
    (hj : HasFDerivAt J d (G ∘ a)) (hg : ∀ v, d v = ∑ i, g i * v i)
    (ha : ∀ i, a i ∈ Icc (lo i) (hi i)) (hb : ∀ i, b i ∈ Icc (lo i) (hi i))
    (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 ≤ C i)
    (hp : ∀ i, z i = proj (lo i) (hi i) (a i) (g i) (r i))
    (hi' : ∀ i, Initial G (a i) (z i) (C i)) :
    J (G ∘ a) - (∑ i, C i*(g i)^2/(2*r i)) + (∑ i, r i*D γ (b i) (z i)) ≤
      J (G ∘ b) := by
  have he := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => h.debit (hr i) (ha i) (hb i) (hp i) (hc i) (hi' i))
  rw [Finset.sum_sub_distrib] at he
  linarith only [he,support_box h hconv ha' hb' hj hg]

/-- Combining switch estimates preserves both the cost relative to the
common prediction and the dispersion of the individual predictions. -/
theorem average_switch_bounds {κ : Type*} [Fintype κ]
    (h : Cdf G γ) (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j) (W : ∑ j, w j = 1)
    (y : κ → ι → ℝ) (p : κ → ℝ) (b r : ι → ℝ) (v : ℝ)
    (bound : ∀ j, p j + ∑ i, r i*D γ (b i) (y j i) ≤ v) :
    let m : ι → ℝ := fun i => ∑ j, w j*y j i
    (∑ j, w j*p j) + (∑ i, r i*D γ (b i) (m i)) +
        (∑ i, r i * ∑ j, w j * D γ (m i) (y j i)) ≤ v := by
  intro m
  have key (i : ι) : D γ (b i) (m i) + ∑ j, w j * D γ (m i) (y j i) =
      ∑ j, w j * D γ (b i) (y j i) := by
    have he := common_prediction h w (fun j => y j i) (b i) (m i)
      (by rw [W,one_mul])
    rw [W,one_mul] at he
    exact he.symm
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (bound j) (hw j))
  rw [←Finset.sum_mul, W, one_mul] at hh
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hh
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun j i => w j * (r i * D γ (b i) (y j i)))] at hh
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine le_trans (le_of_eq (congrArg (fun t => (∑ j, w j*p j) + t) ?_)) hh
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←mul_add, key i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

#print axioms scaled_convex
#print axioms support_box
#print axioms cut_motion_of_convex_sub
#print axioms average_switch_bounds
end WitsExt.Motion
