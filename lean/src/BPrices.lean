import BEven
/-! Binary prices and projected risks, including weights that vanish. -/
noncomputable section
namespace WitsExt.Gap
open Set Real MeasureTheory MainPaper.Budget
open AppendixA (phi phi_pos)
open AppendixB (project project_sq)
set_option maxHeartbeats 1500000
variable {g : ℝ → ℝ} {z s w d : ℝ} {ρ : Weight}

theorem B_le (ρ : Weight) (hw : 0 ≤ w) (d : ℝ) : B ρ w d ≤ d^2 := by
  rw [formula]
  have hi := (AppendixA.Tail.int_phi.comp_sub_right d).mul_const (d^2)
  have h : (∫ y, phi (y-d)*d^2) = d^2 := by
    rw [integral_mul_const,integral_sub_right_eq_self,AppendixA.phi_integral,one_mul]
  refine (integral_mono (term_int ρ hw d) hi ?_).trans_eq h
  intro y
  have ha := mul_nonneg hw (mul_nonneg (ρ.lo y) (phi_pos y).le)
  have hb := phi_pos (y-d)
  unfold term
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_iff₀ (add_pos_of_nonneg_of_pos ha hb)]
  linarith only [sq_nonneg (phi (y-d))]

lemma project_int (hg : Measurable g) (ρ : Weight) {x : ℝ} (hx : x ∈ uIcc s z) :
    Integrable (loss ρ x (project s z g)) := by
  have hp : Measurable (project s z g) :=
    measurable_const.max (measurable_const.min hg)
  apply ((den_int ρ x).mul_const ((max s z-min s z)^2)).mono_nonneg
  · exact ((den_meas ρ x).mul ((hp.sub measurable_const).pow_const 2)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => mul_nonneg (pos ρ x y) (sq_nonneg _)
  refine Filter.Eventually.of_forall fun y => mul_le_mul_of_nonneg_left ?_ (pos ρ x y)
  have hl : min s z ≤ project s z g y := le_max_left _ _
  have hr : project s z g y ≤ max s z := max_le min_le_max (min_le_left _ _)
  rw [← sq_abs (project s z g y-x)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [hx.2],by linarith [hx.1]⟩) 2

theorem project_le (hg : Measurable g) {x : ℝ} (hx : x ∈ uIcc s z)
    (hi : Integrable (loss ρ x g)) :
    E ρ x (project s z g) ≤ E ρ x g :=
  integral_mono (project_int hg ρ hx) hi fun y =>
    mul_le_mul_of_nonneg_left (project_sq g hx y) (pos ρ x y)

def projected (g : ℝ → ℝ) (s z : ℝ) := E one s (project s z g)

/-- Use main Lemma 4.2 on the physically translated pair. -/
theorem projection_price (hg : Measurable g) (hw : 0 < w)
    (hi : Integrable (loss ρ z g)) {ξ : ℝ} (hb : E ρ z g ≤ ξ) :
    B ρ w |s-z| - w*ξ ≤ projected g s z := by
  rw [← physical]
  apply Binary.dual_bound (pair_data ρ z s) (r:=ξ) (q:=projected g s z) _ ⟨w,hw.le,rfl⟩
  refine ⟨project s z g,measurable_const.max (measurable_const.min hg),?_,
    (project_le hg right_mem_uIcc hi).trans hb,rfl⟩
  intro i
  cases i
  · exact project_int hg ρ right_mem_uIcc
  · exact project_int hg one left_mem_uIcc

lemma project_clip (g : ℝ → ℝ) (s z y : ℝ) :
    project s z g y = clip (min s z) (max s z) (g y) := by
  unfold project clip
  rw [min_comm (g y)]

/-- Main Lemma 4.3 at the middle target, for an arbitrary measurable
estimator with finite risk at that target alone. -/
theorem adjacent {l r : ℝ} (hl : l ≤ s) (hr : s ≤ r)
    (hg : Measurable g) (hi : Integrable (loss one s g)) :
    projected g s l + projected g s r ≤ E one s g := by
  have hL := project_int (s:=s) (z:=l) hg one left_mem_uIcc
  have hR := project_int (s:=s) (z:=r) hg one left_mem_uIcc
  unfold projected E
  rw [← integral_add hL hR]
  apply integral_mono (hL.add hR) hi
  intro y
  simp only [Pi.add_apply,loss,← mul_add,project_clip,min_eq_right hl,max_eq_left hl,
    min_eq_left hr,max_eq_right hr]
  exact mul_le_mul_of_nonneg_left (clip_split hl hr (g y)) (pos _ _ _)

structure Family (ι : Type*) where
  weight : ι → Weight
  ξ : ι → ℝ
  nonneg : ∀ i, 0 ≤ ξ i

namespace Family
variable {ι : Type*} (F : Family ι)
def bounds (d : ℝ) : Set ℝ := {b | ∃ i w, 0 < w ∧ b = B (F.weight i) w d - w * F.ξ i}
def P (d : ℝ) := sSup (F.bounds d)
def Valid (g : ℝ → ℝ) (z : ℝ) : Prop :=
  ∀ i, Integrable (loss (F.weight i) z g) ∧ E (F.weight i) z g ≤ F.ξ i

theorem bounded (d : ℝ) : BddAbove (F.bounds d) := by
  refine ⟨d^2,?_⟩
  rintro _ ⟨i,w,hw,rfl⟩
  exact (sub_le_self _ (mul_nonneg hw.le (F.nonneg i))).trans (B_le _ hw.le _)

theorem lower (d : ℝ) (i : ι) (hw : 0 < w) :
    B (F.weight i) w d - w * F.ξ i ≤ F.P d :=
  le_csSup (F.bounded d) ⟨i,w,hw,rfl⟩

theorem projected_bound (hg : Measurable g) (hv : F.Valid g z) (s : ℝ) :
    F.P |s-z| ≤ projected g s z := by
  rcases (F.bounds |s-z|).eq_empty_or_nonempty with he|hne
  · rw [P,he,Real.sSup_empty]
    exact integral_nonneg fun y => mul_nonneg (pos _ _ y) (sq_nonneg _)
  apply csSup_le hne
  rintro _ ⟨i,w,hw,rfl⟩
  exact projection_price hg hw (hv i).1 (hv i).2

theorem radius {c C b R L d₀ : ℝ} (hL : 0 < L)
    (hR : R ≤ (b-c)/L) (hd : d₀ < |s-z|)
    (hs : ∀ d, d₀ < d → min C (b-L*d) ≤ F.P d)
    (hg : Measurable g) (hv : F.Valid g z) (hi : Integrable (loss one s g))
    (hC : E one s g < C) :
    c+L*(R-|s-z|) ≤ projected g s z := by
  have hh := (hs _ hd).trans (F.projected_bound hg hv s)
  have hp : projected g s z < C :=
    (project_le hg (left_mem_uIcc (a:=s) (b:=z)) hi).trans_lt hC
  have hb : b-L*|s-z| ≤ projected g s z := (min_le_iff.mp hh).resolve_left hp.not_ge
  linarith only [hb,(le_div_iff₀ hL).mp hR]
end Family
end WitsExt.Gap
