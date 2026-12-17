import ARisk
import TiltPair

/-! Overlap penalties for selected lists. Each right edge charges only the positive
part of the estimation error at its left site and the negative part at its right site.
The argument allows vanishing densities, isolated sites, and the empty list. -/
noncomputable section
namespace AppendixB
open AppendixA MeasureTheory Real Finset
set_option maxHeartbeats 1500000

namespace Overlap

theorem harmonic_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : ℝ) :
    (p+q)^2 * Tilt.harmonic a b ≤ a*p^2 + b*q^2 := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hz|hz
  · rw [Tilt.harmonic,← hz,div_zero,mul_zero]
    positivity
  rw [Tilt.harmonic,← mul_div_assoc,div_le_iff₀ hz]
  linarith only [sq_nonneg (a*p-b*q)]

theorem split_le {a b z Z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z ≤ Z) (v : ℝ) :
    (Z-z)^2 * Tilt.harmonic a b ≤ a*(max (v-z) 0)^2 + b*(max (Z-v) 0)^2 := by
  have h : Z-z ≤ max (v-z) 0 + max (Z-v) 0 := by
    linarith [le_max_left (v-z) 0,le_max_left (Z-v) 0]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hz) h 2)
    (show 0 ≤ Tilt.harmonic a b by unfold Tilt.harmonic; positivity)).trans
    (harmonic_le ha hb _ _)

theorem split_eq (a z v : ℝ) :
    a*(max (v-z) 0)^2 + a*(max (z-v) 0)^2 = a*(v-z)^2 := by
  rcases le_total v z with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I] {E : Finset (I × I)}

theorem sum_inj {j : I × I → I} (hj : Set.InjOn j ↑E) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ e ∈ E, f (j e) ≤ ∑ i, f i := by
  rw [← sum_image hj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hf _)

/-- No distributional assumptions are needed for the pointwise list comparison. -/
theorem point {z a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hz : ∀ e ∈ E, z e.1 ≤ z e.2)
    (hl : Set.InjOn Prod.fst (E : Set (I × I))) (hr : Set.InjOn Prod.snd (E : Set (I × I))) (v : ℝ) :
    ∑ e ∈ E, (z e.2-z e.1)^2 * Tilt.harmonic (a e.1) (a e.2) ≤
      ∑ i, a i*(v-z i)^2 := by
  let f (i : I) := a i*(max (v-z i) 0)^2
  let g (i : I) := a i*(max (z i-v) 0)^2
  calc
    _ ≤ ∑ e ∈ E, (f e.1 + g e.2) :=
      sum_le_sum fun e he => split_le (ha _) (ha _) (hz e he) v
    _ = (∑ e ∈ E, f e.1) + ∑ e ∈ E, g e.2 := sum_add_distrib
    _ ≤ (∑ i, f i) + ∑ i, g i := add_le_add
      (sum_inj hl f (fun i => mul_nonneg (ha i) (sq_nonneg _)))
      (sum_inj hr g (fun i => mul_nonneg (ha i) (sq_nonneg _)))
    _ = _ := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => split_eq _ _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem harmonic_integrable {u v : Ω → ℝ} (hu : ∀ y, 0 ≤ u y) (hv : ∀ y, 0 ≤ v y)
    (hmu : Measurable u) (hmv : Measurable v) (hi : Integrable u μ) :
    Integrable (fun y => Tilt.harmonic (u y) (v y)) μ := by
  apply hi.mono_nonneg
  · exact ((hmu.mul hmv).div (hmu.add hmv)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y =>
      div_nonneg (mul_nonneg (hu y) (hv y)) (add_nonneg (hu y) (hv y))
  · refine Filter.Eventually.of_forall fun y => ?_
    simpa using harmonic_le (hu y) (hv y) 1 0

/-- The overlap part of the comparison, valid with any common observation measure. -/
theorem integrated {z : I → ℝ} {a : I → Ω → ℝ} {g : Ω → ℝ}
    (ha : ∀ i y, 0 ≤ a i y) (hm : ∀ i, Measurable (a i)) (hi : ∀ i, Integrable (a i) μ)
    (he : ∀ i, Integrable (fun y => a i y * (g y-z i)^2) μ)
    (hz : ∀ e ∈ E, z e.1 ≤ z e.2)
    (hl : Set.InjOn Prod.fst (E : Set (I × I))) (hr : Set.InjOn Prod.snd (E : Set (I × I))) :
    ∑ e ∈ E, (z e.2-z e.1)^2 * ∫ y, Tilt.harmonic (a e.1 y) (a e.2 y) ∂μ ≤
      ∑ i, ∫ y, a i y * (g y-z i)^2 ∂μ := by
  let f (e : I × I) (y : Ω) := (z e.2-z e.1)^2 * Tilt.harmonic (a e.1 y) (a e.2 y)
  let k (i : I) (y : Ω) := a i y * (g y-z i)^2
  have hf (e : I × I) (_ : e ∈ E) : Integrable (f e) μ :=
    (harmonic_integrable (ha e.1) (ha e.2) (hm _) (hm _) (hi _)).const_mul _
  have hk (i : I) (_ : i ∈ (univ : Finset I)) : Integrable (k i) μ := he i
  have h := integral_mono (integrable_finsetSum E hf) (integrable_finsetSum univ hk)
    (fun y => point (a:=fun i => a i y) (fun i => ha i y) hz hl hr (g y))
  rw [integral_finsetSum E hf,integral_finsetSum univ hk] at h
  simpa only [f,k,integral_const_mul] using h

theorem U_nonneg (A : Bool) {w : ℝ} (hw : 0 ≤ w) (z y : ℝ) :
    0 ≤ Tilt.U A w z y :=
  mul_nonneg (mul_nonneg hw (Tilt.rho_bounds A _).1) (phi_pos _).le

theorem U_measurable (A : Bool) (w z : ℝ) : Measurable (Tilt.U A w z) := by
  unfold Tilt.U
  cases A <;> simp only [Tilt.rho,Tilt.extra,Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem U_integrable (A : Bool) {w : ℝ} (hw : 0 ≤ w) (z : ℝ) :
    Integrable (Tilt.U A w z) volume := by
  apply ((Tail.int_phi.comp_sub_right z).const_mul w).mono_nonneg
  · exact (U_measurable A w z).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (U_nonneg A hw z)
  · exact Filter.Eventually.of_forall fun y =>
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw (Tilt.rho_bounds A _).2)
        (phi_pos _).le

theorem U_error {g : ℝ → ℝ} (hg : Estimator g) (A : Bool) (w z : ℝ) :
    Integrable (fun y => Tilt.U A w z y * (g y-z)^2) volume ∧
      (∫ y, Tilt.U A w z y * (g y-z)^2) = w * (if A then mark g z else risk g z) := by
  let f := if A then markAt g z else riskAt g z
  have hf : Integrable f volume := by
    unfold f
    split
    · exact hg.int_mark z
    exact hg.int_risk z
  have h : (fun y => Tilt.U A w z y * (g y-z)^2) = fun y => w * f (y-z) := by
    funext y
    change w * Tilt.rho A (y-z) * phi (y-z) * (g y-z)^2 = _
    cases A <;> simp [f,Tilt.rho,Tilt.extra,mask,markAt,riskAt,err] <;> ring
  rw [h,integral_const_mul,integral_sub_right_eq_self f z]
  exact ⟨(hf.comp_sub_right z).const_mul w,by cases A <;> rfl⟩

end Overlap

open AppendixC.Source

theorem trueCredit_nonpos {I : Type*} [Fintype I] [DecidableEq I]
    (B : Book I) {t : Grid.Rows} (hw : Grid.adjacentCheck t = true)
    (hl : Set.InjOn Prod.fst (B.edges : Set (I × I)))
    (hr : Set.InjOn Prod.snd (B.edges : Set (I × I))) {g : ℝ → ℝ} (hg : Estimator g)
    (hm : ∀ i, (if (B.A i).mask then mark g (B.A i).site else risk g (B.A i).site) ≤
      B.trueMark i) : B.trueCredit t ≤ 0 := by
  have hw' := B.trueW_nonneg hw
  have hi (i : I) := Overlap.U_error hg (B.A i).mask (B.trueW t i) (B.A i).site
  rw [B.trueCredit_eq t, sub_nonpos]
  refine le_trans (Overlap.integrated (a:=B.signal t) (z:=fun i => (B.A i).site) (g:=g)
    (fun i => Overlap.U_nonneg _ (hw' i) _) (fun i => Overlap.U_measurable _ _ _)
    (fun i => Overlap.U_integrable _ (hw' i) _) (fun i => (hi i).1)
    (fun e he => by linarith only [B.sep e he]) hl hr) ?_
  exact sum_le_sum fun i _ => (hi i).2.le.trans (mul_le_mul_of_nonneg_left (hm i) (hw' i))

#print axioms Overlap.integrated
#print axioms trueCredit_nonpos
end AppendixB
