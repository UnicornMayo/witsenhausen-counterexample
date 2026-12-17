import EEndMotion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Hessian and piecewise scalar forms of the mass-coordinate
inequality. The auxiliary directional hypothesis is automatic. -/
noncomputable section
namespace AppendixE.End
open Set
set_option maxHeartbeats 1900000
variable {ι : Type*} [Fintype ι] {G γ : ℝ → ℝ}
variable {g r a b z l u C : ι → ℝ}
variable {J : (ι → ℝ) → ℝ}

/-- The second derivative in mass coordinates dominates the diagonal
quadratic form on every direction at every switch in the box. -/
def HessianLower (G γ : ℝ → ℝ) (J : (ι → ℝ) → ℝ) (l u r : ι → ℝ) :=
  ∀ c : ι → ℝ, (∀ i, c i ∈ Icc (l i) (u i)) →
    HasFDerivAt J (fderiv ℝ J (G ∘ c)) (G ∘ c) ∧
    ∃ H : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fderiv ℝ J) H (G ∘ c) ∧
      ∀ v, (∑ i, r i*(v i)^2 / γ (c i)) ≤ H v v

theorem HessianLower.along (hs : HessianLower G γ J l u r) (h : Cdf G γ)
    (ha : ∀ i, a i ∈ Icc (l i) (u i)) (hb : ∀ i, b i ∈ Icc (l i) (u i))
    (hg : ∀ v, fderiv ℝ J (G ∘ a) v = ∑ i, g i * v i) :
    Directional G γ J a b g r := by
  let x (t : ℝ) (i : ι) := coord G (a i) (b i) t
  let v (i : ι) := G (b i)-G (a i)
  let j (t : ℝ) := fderiv ℝ J (x t) v
  have hx (t : ℝ) : HasDerivAt x v t :=
    hasDerivAt_pi.mpr fun i => coord_has G (a i) (b i) t
  have hj (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (path G J a b) (j t) t ∧
      ∃ d, HasDerivAt j d t ∧ lower G γ a b r t ≤ d := by
    let c (i : ι) := cut G (a i) (b i) t
    have hm (i : ι) : G (c i) = x t i ∧ c i ∈ uIcc (a i) (b i) :=
      h.has_mass (coord_between G (a i) (b i) ht)
    have hc (i : ι) : c i ∈ Icc (l i) (u i) :=
      ⟨(le_min (ha i).1 (hb i).1).trans (hm i).2.1,
        (hm i).2.2.trans (max_le (ha i).2 (hb i).2)⟩
    have he : G ∘ c = x t := funext fun i => (hm i).1
    obtain ⟨h₀,H,h₁,h₂⟩ := hs c hc
    rw [he] at h₀ h₁
    refine ⟨h₀.comp_hasDerivAt t (hx t),H v v,?_,h₂ v⟩
    have hd := (h₁.comp_hasDerivAt t (hx t)).clm_apply (hasDerivAt_const t v)
    simpa only [map_zero,add_zero] using! hd
  refine ⟨⟨j,∅,fun t ht => (hj t ht).1,?_,?_,fun t ht _ => (hj t (Ioo_subset_Icc_self ht)).2⟩⟩
  · intro t ht
    obtain ⟨d,hd,_⟩ := (hj t ht).2
    exact hd.continuousAt.continuousWithinAt
  have he : x 0 = G ∘ a := by ext i;simp [x,coord]
  unfold j
  rw [he,hg]

theorem cut_motion_hessian (h : Cdf G γ) (hs : HessianLower G γ J l u r)
    (hg : ∀ v, fderiv ℝ J (G ∘ a) v = ∑ i, g i * v i)
    (ha : ∀ i, a i ∈ Icc (l i) (u i)) (hb : ∀ i, b i ∈ Icc (l i) (u i))
    (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 ≤ C i)
    (hp : ∀ i, z i = proj (l i) (u i) (a i) (g i) (r i))
    (hi : ∀ i, Initial G (a i) (z i) (C i)) :
    J (G ∘ a) - (∑ i, C i*(g i)^2/(2*r i)) + (∑ i, r i*D γ (b i) (z i)) ≤ J (G ∘ b) :=
  cut_motion h (hs.along h ha hb hg) ha hb hr hc hp hi

#print axioms cut_motion_hessian
end AppendixE.End

namespace AppendixE.End
open Set
set_option maxHeartbeats 1800000

/-- Piecewise C² variant. The exceptional set is in mass coordinates
and can include any finite number of breakpoints. -/
theorem cut_motion_scalar {G γ J j : ℝ → ℝ} {a b l u r C z : ℝ}
    (h : Cdf G γ) (s : Finset ℝ)
    (hd : ∀ x ∈ Icc (G l) (G u), HasDerivAt J (j x) x)
    (hj : ContinuousOn j (Icc (G l) (G u)))
    (hh : ∀ x ∈ Ioo (G l) (G u), x ∉ s →
      ∃ B, HasDerivAt j B x ∧ r/γ (quantile G x) ≤ B)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    (hr : 0 < r) (hc : 0 ≤ C)
    (hp : z = proj l u a (j (G a)) r) (hi : Initial G a z C) :
    J (G a) - C*(j (G a))^2/(2*r) + r*D γ b z ≤ J (G b) := by
  classical
  let v := G b-G a
  let x := coord G a b
  let F (y : Unit → ℝ) := J (y ())
  let A (_ : Unit) := a
  let B (_ : Unit) := b
  have hx (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x t ∈ Icc (G l) (G u) := by
    have h₁ := coord_between G a b ht
    exact ⟨(le_min (h.strict.monotone ha.1) (h.strict.monotone hb.1)).trans h₁.1,
      h₁.2.trans (max_le (h.strict.monotone ha.2) (h.strict.monotone hb.2))⟩
  have hv (t : ℝ) : HasDerivAt x v t := coord_has G a b t
  have hs : Directional G γ F A B (fun _ => j (G a)) (fun _ => r) := by
    let exc := insert (G l) (insert (G u) s)
    refine ⟨⟨fun t => j (x t)*v,exc.image (fun w => (w-G a)/v),?_,?_,?_,?_⟩⟩
    · intro t ht
      exact (hd (x t) (hx t ht)).comp t (hv t)
    · exact (hj.comp (fun t _ => (hv t).continuousAt.continuousWithinAt) hx).mul
        continuousOn_const
    · simp [x,coord,A,B,v]
    intro t ht ht'
    by_cases h₀ : v = 0
    · refine ⟨0,by simpa only [h₀,mul_zero] using hasDerivAt_const t (0:ℝ),?_⟩
      change G b-G a = 0 at h₀
      simp [lower,A,B,h₀]
    have he : x t ∉ exc := by
      intro hs
      apply ht'
      apply Finset.mem_image.mpr
      refine ⟨x t,hs,?_⟩
      change (G a+t*v-G a)/v=t
      field_simp
      ring
    simp only [exc,Finset.mem_insert,not_or] at he
    have ht₁ := hx t (Ioo_subset_Icc_self ht)
    obtain ⟨d,hd',hd''⟩ := hh _ ⟨ht₁.1.lt_of_ne (Ne.symm he.1),ht₁.2.lt_of_ne he.2.1⟩ he.2.2
    refine ⟨d*v*v,((hd'.comp t (hv t)).mul_const v),?_⟩
    simp only [lower,Fintype.sum_unique,A,B,cut]
    change r*v^2/γ (quantile G (x t)) ≤ _
    rw [←div_mul_eq_mul_div,mul_assoc d,←sq]
    exact mul_le_mul_of_nonneg_right hd'' (sq_nonneg v)
  have ht := cut_motion (l:=fun _ => l) (u:=fun _ => u) (z:=fun _ => z)
    (C:=fun _ => C) h hs (fun _ => ha) (fun _ => hb) (fun _ => hr)
      (fun _ => hc) (fun _ => hp) (fun _ => hi)
  simpa only [Fintype.sum_unique,F,Function.comp_apply,A,B] using ht

#print axioms cut_motion_scalar
end AppendixE.End
