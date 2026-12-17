import XMotionBox

/-!
Lemma E.6. When the projected prediction does not move, the condition
on the initial intervals is vacuous. The cost comparison then holds
with zero loss in that coordinate.
-/

noncomputable section
namespace WitsExt.Motion
open Set AppendixE.End

variable {G γ : ℝ → ℝ} {C a z : ℝ}

theorem initial_nonneg (hi : Initial G a z C) (hne : z ≠ a) : 0 ≤ C := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h := (abs_nonneg (G z - G a)).trans (hi z right_mem_uIcc)
  exact nonneg_of_mul_nonneg_left h hp

theorem initial_self (G : ℝ → ℝ) (a C : ℝ) : Initial G a a C := by
  intro y hy
  have he : y = a := by simpa using hy
  simp [he]

theorem initial_max (hi : Initial G a z C) : Initial G a z (max C 0) := by
  by_cases he : z = a
  · rw [he]
    exact initial_self G a _
  rwa [max_eq_left (initial_nonneg hi he)]

/-- The strongest choice that leaves the given bound unchanged
on every nontrivial motion. -/
theorem initial_stopped (hi : Initial G a z C) :
    0 ≤ (if z = a then 0 else C) ∧ Initial G a z (if z = a then 0 else C) := by
  by_cases he : z = a
  · subst z
    exact ⟨by simp,initial_self G a _⟩
  rw [ite_eq_right he]
  exact ⟨initial_nonneg hi he,hi⟩

theorem switch_motion_max {J : ℝ → ℝ} {l u x g r : ℝ}
    (h : Cdf G γ) (hr : 0 < r) (ha : a ∈ Icc l u) (hx : x ∈ Icc l u)
    (hp : z = proj l u a g r) (hc : ConvexOn ℝ (Icc (G l) (G u)) (J-scaled G γ r))
    (hj : HasDerivAt J g (G a)) (hi : Initial G a z C) :
    J (G a)-max C 0*g^2/(2*r)+r*D γ x z ≤ J (G x) :=
  switch_motion_of_convex_sub h hr ha hx hp hc hj (le_max_right _ _) (initial_max hi)

theorem cut_motion_scalar_max {J j : ℝ → ℝ} {l u b r : ℝ}
    (h : Cdf G γ) (s : Finset ℝ)
    (hd : ∀ x ∈ Icc (G l) (G u), HasDerivAt J (j x) x)
    (hj : ContinuousOn j (Icc (G l) (G u)))
    (hh : ∀ x ∈ Ioo (G l) (G u), x ∉ s →
      ∃ B, HasDerivAt j B x ∧ r/γ (quantile G x) ≤ B)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hr : 0 < r)
    (hp : z = proj l u a (j (G a)) r) (hi : Initial G a z C) :
    J (G a) - max C 0*(j (G a))^2/(2*r) + r*D γ b z ≤ J (G b) :=
  cut_motion_scalar h s hd hj hh ha hb hr (le_max_right _ _) hp (initial_max hi)

section
variable {ι : Type*} [Fintype ι] {J : (ι → ℝ) → ℝ}
    {g r a b z l u C : ι → ℝ}

theorem cut_motion_hessian_max (h : Cdf G γ) (hs : HessianLower G γ J l u r)
    (hg : ∀ v, fderiv ℝ J (G ∘ a) v = ∑ i, g i * v i)
    (ha : ∀ i, a i ∈ Icc (l i) (u i)) (hb : ∀ i, b i ∈ Icc (l i) (u i))
    (hr : ∀ i, 0 < r i)
    (hp : ∀ i, z i = proj (l i) (u i) (a i) (g i) (r i))
    (hi : ∀ i, Initial G (a i) (z i) (C i)) :
    J (G ∘ a) - (∑ i, max (C i) 0*(g i)^2/(2*r i)) +
      (∑ i, r i*D γ (b i) (z i)) ≤ J (G ∘ b) :=
  cut_motion_hessian h hs hg ha hb hr (fun _ => le_max_right _ _) hp
    (fun i => initial_max (hi i))

theorem cut_motion_hessian_stopped (h : Cdf G γ) (hs : HessianLower G γ J l u r)
    (hg : ∀ v, fderiv ℝ J (G ∘ a) v = ∑ i, g i * v i)
    (ha : ∀ i, a i ∈ Icc (l i) (u i)) (hb : ∀ i, b i ∈ Icc (l i) (u i))
    (hr : ∀ i, 0 < r i)
    (hp : ∀ i, z i = proj (l i) (u i) (a i) (g i) (r i))
    (hi : ∀ i, Initial G (a i) (z i) (C i)) :
    J (G ∘ a) - (∑ i, (if z i = a i then 0 else C i)*(g i)^2/(2*r i)) +
      (∑ i, r i*D γ (b i) (z i)) ≤ J (G ∘ b) :=
  cut_motion_hessian h hs hg ha hb hr (fun i => (initial_stopped (hi i)).1) hp
    (fun i => (initial_stopped (hi i)).2)
end

/-- The obstruction exists for every positive continuous density, even
with equality in the curvature bound on a nondegenerate interval.
Choose a lower endpoint as reference, add a linear term to the potential
to make its mass derivative one there, and take the actual switch there.
The projected step is zero and the estimate with C = -1 fails strictly. -/
theorem negative_initial_counterexample (h : Cdf G γ) {u : ℝ} (hu : a < u) :
    ∃ J j : ℝ → ℝ,
      (∀ x ∈ Icc (G a) (G u), HasDerivAt J (j x) x) ∧
      ContinuousOn j (Icc (G a) (G u)) ∧
      (∀ x ∈ Icc (G a) (G u), HasDerivAt j (1 / γ (quantile G x)) x) ∧
      a ∈ Icc a u ∧ j (G a) = 1 ∧ a = proj a u a (j (G a)) 1 ∧
      Initial G a a (-1) ∧
      J (G a) < J (G a) - (-1)*(j (G a))^2/(2*1) + 1*D γ a a := by
  let J := fun x => potential G γ x + (1-a)*x
  let j := fun x => quantile G x + (1-a)
  have hm (x : ℝ) (hx : x ∈ Icc (G a) (G u)) : G (quantile G x) = x :=
    (h.has_mass (a:=a) (b:=u) (by rwa [uIcc_of_le (h.strict hu).le])).1
  have hd (x : ℝ) (hx : x ∈ Icc (G a) (G u)) :
      HasDerivAt j (1 / γ (quantile G x)) x := by
    rw [one_div]
    exact (h.inv_deriv (hm x hx)).add_const _
  have hg : j (G a) = 1 := by unfold j; rw [h.inv]; ring
  refine ⟨J,j,?_,fun x hx => (hd x hx).continuousAt.continuousWithinAt,hd,
    ⟨le_rfl,hu.le⟩,hg,?_,initial_self _ _ _,?_⟩
  · intro x hx
    exact ((potential_deriv h (hm x hx)).add
      ((hasDerivAt_id' x).const_mul (1-a))).congr_deriv (by unfold j; ring)
  · rw [hg,proj,max_eq_left (min_le_of_right_le (by linarith))]
  · rw [hg,show D γ a a = 0 by simp [D]]
    linarith

#print axioms initial_nonneg
#print axioms initial_self
#print axioms initial_max
#print axioms initial_stopped
#print axioms switch_motion_max
#print axioms cut_motion_scalar_max
#print axioms cut_motion_hessian_max
#print axioms cut_motion_hessian_stopped
#print axioms negative_initial_counterexample
end WitsExt.Motion
