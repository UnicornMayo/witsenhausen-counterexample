import MainVerified
import SiteTransfer
import VerifiedGeneralBCD
import XABLink
import XACLink
import XDLink
import XPairDomain
/-! Appendix B in 9b0d135 writes the price as a supremum of suprema.
A positive real w is indexed by a subtype to exclude nonpositive weights. -/
noncomputable section
namespace WitsExt.Gap.Family
variable {ι : Type*} (F : Family ι)

def rowPrices (d : ℝ) (i : ι) : Set ℝ :=
  Set.range fun w : {v : ℝ // 0 < v} => B (F.weight i) w.val d - w.val * F.ξ i

theorem row_nonempty (d : ℝ) (i : ι) : (F.rowPrices d i).Nonempty :=
  ⟨_, ⟨⟨1,one_pos⟩,rfl⟩⟩

theorem row_subset (d : ℝ) (i : ι) : F.rowPrices d i ⊆ F.bounds d := by
  rintro _ ⟨w,rfl⟩
  exact ⟨i,w.val,w.property,rfl⟩

theorem nested_supremum (d : ℝ) :
    F.P d = ⨆ i : ι, ⨆ w : {v : ℝ // 0 < v},
      B (F.weight i) w.val d - w.val * F.ξ i := by
  change F.P d = sSup (Set.range (fun i => sSup (F.rowPrices d i)))
  have hl (i : ι) : sSup (F.rowPrices d i) ≤ F.P d := by
    refine csSup_le (F.row_nonempty d i) fun x hx => ?_
    exact le_csSup (F.bounded d) (F.row_subset d i hx)
  have hb : BddAbove (Set.range (fun i => sSup (F.rowPrices d i))) := by
    refine ⟨F.P d, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact hl i
  rcases isEmpty_or_nonempty ι with he|hi
  · have h₁ : F.bounds d = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h =>
      he.false h.choose
    have h₂ : Set.range (fun i => sSup (F.rowPrices d i)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => he.false h.choose
    rw [P,h₁,h₂]
  let i : ι := Classical.choice hi
  apply le_antisymm
  · apply csSup_le (show (F.bounds d).Nonempty from ⟨_,i,1,one_pos,rfl⟩)
    rintro _ ⟨j,w,hw,rfl⟩
    have hm : B (F.weight j) w d - w * F.ξ j ∈ F.rowPrices d j :=
      ⟨⟨w,hw⟩,rfl⟩
    exact (le_csSup ((F.bounded d).mono (F.row_subset d j)) hm).trans
      (le_csSup hb ⟨j,rfl⟩)
  · refine csSup_le (show (Set.range (fun j => sSup (F.rowPrices d j))).Nonempty from ⟨_,i,rfl⟩) ?_
    rintro _ ⟨j,rfl⟩
    exact hl j
#print axioms nested_supremum
end WitsExt.Gap.Family

/-! A supplementary check of the simultaneous-perturbation paragraph.
At any fixed observation, U and V are the two signed numerator increments.
Their denominators and the joint density have the same value at zero. -/
noncomputable section
namespace WitsReview
open MeasureTheory

lemma first_variation {U P : ℝ → ℝ} {a b p : ℝ}
    (hu : U 0 = 0) (hp : P 0 = p) (h : 0 < p)
    (hu' : HasDerivAt U a 0) (hp' : HasDerivAt P b 0) :
    HasDerivAt (fun t => U t / P t) (a / p) 0 := by
  have hn : P 0 ≠ 0 := hp ▸ h.ne'
  have hv := hu'.div hp' hn
  rw [show (a * P 0 - U 0 * b) / P 0 ^ 2 = a / p by rw [hu,hp,zero_mul,sub_zero]; field_simp] at hv
  exact hv

theorem two_variations {U V P Q : ℝ → ℝ} {a b r s p : ℝ}
    (hu : U 0 = 0) (hv : V 0 = 0) (hp : P 0 = p) (hq : Q 0 = p) (h : 0 < p)
    (hu' : HasDerivAt U a 0) (hv' : HasDerivAt V b 0)
    (hp' : HasDerivAt P r 0) (hq' : HasDerivAt Q s 0) :
    HasDerivAt (fun t => (U t + V t)/(P t + Q t - p))
      (deriv (fun t => U t / P t) 0 + deriv (fun t => V t / Q t) 0) 0 := by
  rw [(first_variation hu hp h hu' hp').deriv, (first_variation hv hq h hv' hq').deriv,
    ← add_div]
  have hz : (fun t => U t + V t) 0 = 0 := by simp [hu,hv]
  have hd : (fun t => P t + Q t - p) 0 = p := by simp [hp,hq]
  exact first_variation hz hd h (hu'.add hv') ((hp'.add hq').sub_const _)

/-- The mixed term is integrable by the two separate energy bounds. -/
theorem saving_cross {p f g : ℝ → ℝ}
    (hp : Measurable p) (hf : Measurable f) (hg : Measurable g)
    (h0 : ∀ y, 0 ≤ p y)
    (hi : Integrable fun y => p y * f y ^ 2)
    (hj : Integrable fun y => p y * g y ^ 2) :
    Integrable (fun y => p y * f y * g y) ∧
    (∫ y, p y * (f y + g y)^2) =
      (∫ y, p y * f y^2) + (∫ y, p y * g y^2) + 2 * ∫ y, p y * f y * g y := by
  have hm : Integrable (fun y => p y * f y * g y) := by
    refine (hi.add hj).mono' (((hp.mul hf).mul hg).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    have h₁ := mul_nonneg (h0 y) (sq_nonneg (f y + g y))
    have h₂ := mul_nonneg (h0 y) (sq_nonneg (f y - g y))
    constructor <;> linarith only [h₁,h₂]
  refine ⟨hm,?_⟩
  have he : (fun y => p y * (f y + g y)^2) =
      fun y => (p y * f y^2 + p y * g y^2) + 2 * (p y * f y * g y) := by funext y; ring
  have ha : Integrable (fun y => p y * f y^2 + p y * g y^2) := hi.add hj
  rw [he,integral_add ha (hm.const_mul 2),integral_add hi hj,integral_const_mul]

#print axioms first_variation
#print axioms two_variations
#print axioms saving_cross
end WitsReview

namespace WitsReview
open AppendixD AppendixA Set

/-- The sharper slope bound at every retained branch, up to the endpoints
of its canonical continuation. -/
theorem retained_rate {S g : ℝ → ℝ} {y L U z : ℝ}
    (hS : Response S g) (h : Retained S g y L U z) :
    risk g y ≤ 0.17 ∧ ∀ x ∈ Icc L U,
      HasDerivAt (branch g y) (rate g y x) x ∧
      0 < rate g y x ∧ rate g y x < 0.041 + 0.033 * 0.17 ∧ rate g y x < 0.047 := by
  obtain ⟨p,_,hp,hh⟩ := h.seg.tight hS h.isolated
  have hlo := h.seg.center.low
  refine ⟨hlo,fun x hx => ⟨h.seg.derivative hS.analytic hx,
    ((h.seg.short x hx).smooth h.seg.est hS.analytic).2.2.1, ?_, ?_⟩⟩
  all_goals linarith only [hp,hlo,(hh x hx).2]

#print axioms retained_rate
end WitsReview
