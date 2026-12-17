import MBudgetSpace
noncomputable section
namespace MainPaper.Budget
open MeasureTheory
set_option maxHeartbeats 1200000

def clip (a b z : ℝ) := max a (min z b)
def proj {ι : Type} (h : ι → ℝ → ℝ) (i j : ι) (g : ℝ → ℝ) (y : ℝ) :=
  clip (h i y) (h j y) (g y)

theorem clip_bounds {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
    (0 ≤ b - clip a b z ∧ b - clip a b z ≤ max (b-z) 0) ∧
    (0 ≤ clip a b z - a ∧ clip a b z - a ≤ max (z-a) 0) := by
  unfold clip
  refine ⟨⟨sub_nonneg.mpr (max_le hab (min_le_right _ _)),?_⟩,
    ⟨sub_nonneg.mpr (le_max_left _ _),?_⟩⟩
  · rcases le_total z b with hz|hz
    · rw [min_eq_left hz]
      exact (sub_le_sub_left (le_max_right _ _) _).trans (le_max_left _ _)
    · rw [min_eq_right hz, max_eq_right hab,sub_self]
      exact le_max_right _ _
  · rw [sub_le_iff_le_add]
    exact max_le (le_add_of_nonneg_left (le_max_right _ _))
      ((min_le_left _ _).trans (sub_le_iff_le_add.mp (le_max_left _ _)))

theorem clip_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (z : ℝ) :
    (clip a b z - b)^2 + (clip b c z - b)^2 ≤ (z-b)^2 := by
  obtain ⟨ha,hb⟩ := (clip_bounds hab z).1
  obtain ⟨hc,hd⟩ := (clip_bounds hbc z).2
  have h1 := pow_le_pow_left₀ ha hb 2
  have h2 := pow_le_pow_left₀ hc hd 2
  have h3 : max (b-z) 0 ^ 2 + max (z-b) 0 ^ 2 = (z-b)^2 := by
    rcases le_total b z with hz|hz
    · rw [max_eq_right (sub_nonpos.mpr hz), max_eq_left (sub_nonneg.mpr hz)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hz), max_eq_right (sub_nonpos.mpr hz)]
      ring
  rw [show (clip a b z - b)^2 = (b - clip a b z)^2 by ring]
  exact (add_le_add h1 h2).trans h3.le

variable {ι : Type} [Fintype ι] {l h : ι → ℝ → ℝ}
namespace Data
variable (d : Data l h) {g : ℝ → ℝ} (hg : MemLp g 2 (ν l))
include d

theorem risk_nonneg (i : ι) (f : ℝ → ℝ) : 0 ≤ risk l h i f :=
  integral_nonneg fun y => mul_nonneg (d.pos i y) (sq_nonneg _)

include hg
theorem proj_mem (i j : ι) : MemLp (proj h i j g) 2 (ν l) :=
  (d.sq i).sup (hg.inf (d.sq j))

theorem interior {i j k : ι} (hij : h i ≤ h j) (hjk : h j ≤ h k) :
    risk l h j (proj h i j g) + risk l h j (proj h j k g) ≤ risk l h j g := by
  have h1 := d.int_err j (d.proj_mem hg i j)
  have h2 := d.int_err j (d.proj_mem hg j k)
  unfold risk
  rw [←integral_add h1 h2]
  apply integral_mono (h1.add h2) (d.int_err j hg)
  intro y
  simp only [Pi.add_apply, err, ← mul_add]
  exact mul_le_mul_of_nonneg_left (clip_split (hij y) (hjk y) (g y)) (d.pos j y)

theorem endpoints {i j : ι} (hij : h i ≤ h j) :
    risk l h i (proj h i j g) ≤ risk l h i g ∧ risk l h j (proj h i j g) ≤ risk l h j g := by
  exact ⟨(le_add_of_nonneg_left (d.risk_nonneg i _)).trans
      (d.interior hg (le_refl (h i)) hij),
    (le_add_of_nonneg_right (d.risk_nonneg j _)).trans (d.interior hg hij (le_refl (h j)))⟩
end Data
end MainPaper.Budget
