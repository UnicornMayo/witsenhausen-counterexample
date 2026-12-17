import DLoss
noncomputable section
namespace AppendixD.Variable
open Real Set MeasureTheory AppendixA Bayes
open Slope (right left)
set_option maxHeartbeats 1600000

def total (r W k l : ℝ) (m : ℝ → ℝ) (z : ℝ) :=
  side r W k (right m) z + side r W l (left m) (-z)

variable {r W k l : ℝ} {m : ℝ → ℝ}

theorem total_bound (hr : 5/4 ≤ r) (hw : 0 ≤ W) (hk : 2*W < k) (hl' : 2*W < l)
    (hm : Monotone m) (hb : ∀ z, m z ∈ Icc (-W) W) :
    Integrable (total r W k l m) (μ r) ∧
      r * (∫ z, total r W k l m z ∂μ r) ≤ delta r W k + delta r W l := by
  let _ := prob hr
  have hR : ∀ z, right m z ∈ Icc 0 W := fun z =>
    ⟨le_max_left _ _,max_le (hw) (by linarith only [(hb z).1])⟩
  have hl : ∀ z, left m z ∈ Icc 0 W := fun z =>
    ⟨le_max_left _ _,max_le (hw) (hb (-z)).2⟩
  obtain ⟨ri,R⟩ := charge hr hk hR (fun _ _ ht => max_le_max le_rfl (neg_le_neg (hm ht)))
  obtain ⟨si,L⟩ := charge hr hl' hl (fun _ _ ht => max_le_max le_rfl (hm (neg_le_neg ht)))
  have rev : Integrable (fun z => side r W l (left m) (-z)) (μ r) :=
    ((reflection r).integrable_comp si.aestronglyMeasurable).mpr si
  refine ⟨ri.add rev,?_⟩
  have hy : MeasurableEmbedding (fun z : ℝ => -z) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  unfold total
  rw [integral_add ri rev,(reflection r).integral_comp hy]
  linarith only [R,L]

lemma fee {z : ℝ} (r W k l : ℝ) (m : ℝ → ℝ) :
    total r W k l m z + (m z)^2 =
      Branch.loss k W (D r z) (max 0 (-m z)) + (max 0 (D r z/2-k))^2 +
      (Branch.loss l W (-D r z) (max 0 (m z)) + (max 0 (-D r z/2-l))^2) := by
  have hd : D r (-z) = -(D r z) := by unfold D q; rw [neg_sq]; ring
  have hm : (max 0 (-m z))^2 + (max 0 (m z))^2 = (m z)^2 := by
    rcases le_total 0 (m z) with h|h
    · rw [max_eq_left (neg_nonpos.mpr h),max_eq_right h]; ring
    · rw [max_eq_right (neg_nonneg.mpr h),max_eq_left h]; ring
  unfold total side tail right left
  rw [hd,neg_neg]
  linarith only [hm]

lemma fee_pos (r W k l : ℝ) (m : ℝ → ℝ) (z : ℝ) : 0 ≤ total r W k l m z + (m z)^2 := by
  rw [fee]
  exact add_nonneg (add_nonneg (le_max_left _ _) (sq_nonneg _))
    (add_nonneg (le_max_left _ _) (sq_nonneg _))

lemma replace {z u y : ℝ} (hw : 0 ≤ W) (hk : 2*W < k) (hl : 2*W < l) (hm : m z ∈ Icc (-W) W)
    (hu : u ≤ W^2/4) (hy : k ≤ y ∨ l ≤ -y) :
    u+(m z)^2-D r z*m z - (total r W k l m z+(m z)^2) ≤ y*(y-D r z) := by
  rw [fee]
  rcases hy with hy|hy
  · have e := Slope.replacement (X:=D r z) hw hm.2 hu hk.le hy
    have hn : 0 ≤ Branch.loss l W (-D r z) (max 0 (m z)) + (max 0 (-D r z/2-l))^2 :=
      add_nonneg (le_max_left _ _) (sq_nonneg _)
    unfold Branch.loss Branch.raw at *
    linarith only [hn,e]
  · have e := Slope.replacement (X:=-D r z) hw
      (show -m z ≤ W by linarith [hm.1]) hu hl.le hy
    have hn : 0 ≤ Branch.loss k W (D r z) (max 0 (-m z)) + (max 0 (D r z/2-k))^2 :=
      add_nonneg (le_max_left _ _) (sq_nonneg _)
    rw [neg_neg] at e
    unfold Branch.loss Branch.raw at *
    linarith only [hn,e]

end AppendixD.Variable
