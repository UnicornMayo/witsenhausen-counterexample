import DSlopeGap

/-! The two physical gap orders are interchangeable. -/
noncomputable section
namespace AppendixD.Gap
open Real Set MeasureTheory NormalTail
open Slope (D increasing right left extra)
set_option maxHeartbeats 1800000

def order (k l : ℝ) : Prop := (k = 18/5 ∧ l = 19/4) ∨ (k = 19/4 ∧ l = 18/5)
def side (k : ℝ) (d : ℝ → ℝ) (z : ℝ) :=
  Branch.loss k W (D z) (d z) - (d z)^2 + extra k z
def total (k l : ℝ) (m : ℝ → ℝ) (z : ℝ) := side k (right m) z + side l (left m) (-z)
def cost (k : ℝ) := if k = 18/5 then (0.0311:ℝ) else 0.0007

local instance : IsProbabilityMeasure NormalTail.μ := probability
variable {k l : ℝ} {m : ℝ → ℝ}

theorem order.gaps (h : order k l) : 2*W ≤ k ∧ 2*W ≤ l := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [W]

theorem oriented {d : ℝ → ℝ} (h : k = 18/5 ∨ k = 19/4)
    (hb : ∀ z, d z ∈ Icc 0 W) (hd : Antitone d) :
    Integrable (side k d) μ ∧ (5/4)*(∫ z, side k d z ∂μ) ≤ cost k+1/20000 := by
  have hk : 18/5 ≤ k := by rcases h with rfl|rfl <;> norm_num
  have hf := gap gaussian.hD (show 2*W < k by unfold W; linarith) hb hd
  obtain ⟨ht,hu⟩ := Slope.small_tail hk gaussian.hZ gaussian.tail
  have bound : ∀ x, 0 ≤ x → x ≤ W → J μ k x - (5/4)*x^2 ≤ cost k := by
    intro x hx hy
    rcases h with rfl|rfl
    · simpa [cost] using (sharp hx hy).1
    · simpa [cost,show (19/4:ℝ) ≠ 18/5 by norm_num] using (sharp hx hy).2
  have he : Integrable (fun z => Branch.loss k W (D z) (d z) - (d z)^2) μ :=
    hf.first.sub hf.square
  refine ⟨he.add ht,?_⟩
  unfold side
  rw [integral_add he ht, integral_sub hf.first hf.square]
  linarith only [charge hf bound,hu]

theorem total_bound (ho : order k l) (hm : Monotone m) (hb : ∀ z, m z ∈ Icc (-W) W) :
    Integrable (total k l m) μ ∧ (5/4)*(∫ z, total k l m z ∂μ) ≤ 0.032 := by
  have h1 : k = 18/5 ∨ k = 19/4 := ho.imp And.left And.left
  have h2 : l = 18/5 ∨ l = 19/4 := ho.symm.imp And.right And.right
  have hr : ∀ z, right m z ∈ Icc 0 W := fun z =>
    ⟨le_max_left _ _,max_le (by norm_num [W]) (by linarith only [(hb z).1])⟩
  have hl : ∀ z, left m z ∈ Icc 0 W := fun z =>
    ⟨le_max_left _ _,max_le (by norm_num [W]) (hb (-z)).2⟩
  obtain ⟨ri,r⟩ := oriented h1 hr (fun _ _ ht => max_le_max le_rfl (neg_le_neg (hm ht)))
  obtain ⟨si,s⟩ := oriented h2 hl (fun _ _ ht => max_le_max le_rfl (hm (neg_le_neg ht)))
  have rev : Integrable (fun z => side l (left m) (-z)) μ :=
    (reflection.integrable_comp si.aestronglyMeasurable).mpr si
  have hb' : cost k + cost l = 0.0318 := by
    rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [cost]
  refine ⟨ri.add rev,?_⟩
  have hy : MeasurableEmbedding (fun z : ℝ => -z) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  unfold total
  rw [integral_add ri rev,reflection.integral_comp hy]
  linarith only [r,s,hb']

lemma fee {z : ℝ} (k l : ℝ) (m : ℝ → ℝ) :
    total k l m z + (m z)^2 =
      Branch.loss k W (D z) (max 0 (-m z)) + (max 0 (D z/2-k))^2 +
      (Branch.loss l W (-D z) (max 0 (m z)) + (max 0 (-D z/2-l))^2) := by
  have hd : D (-z) = -(D z) := by unfold D; rw [neg_sq]; ring
  have hm : (max 0 (-m z))^2 + (max 0 (m z))^2 = (m z)^2 := by
    rcases le_total 0 (m z) with h|h
    · rw [max_eq_left (neg_nonpos.mpr h),max_eq_right h]; ring
    · rw [max_eq_right (neg_nonneg.mpr h),max_eq_left h]; ring
  unfold total side extra right left
  rw [hd,neg_neg]
  linarith only [hm]

lemma fee_pos (k l : ℝ) (m : ℝ → ℝ) (z : ℝ) : 0 ≤ total k l m z + (m z)^2 := by
  rw [fee]
  exact add_nonneg (add_nonneg (le_max_left _ _) (sq_nonneg _))
    (add_nonneg (le_max_left _ _) (sq_nonneg _))

lemma replace {z u y : ℝ} (ho : order k l) (hm : m z ∈ Icc (-W) W)
    (hu : u ≤ W^2/4) (hy : k ≤ y ∨ l ≤ -y) :
    u+(m z)^2-D z*m z - (total k l m z+(m z)^2) ≤ y*(y-D z) := by
  rw [fee]
  rcases hy with hy|hy
  · have e := Slope.replacement (X:=D z) (by norm_num [W] : 0 ≤ W) hm.2 hu ho.gaps.1 hy
    have hn : 0 ≤ Branch.loss l W (-D z) (max 0 (m z)) + (max 0 (-D z/2-l))^2 :=
      add_nonneg (le_max_left _ _) (sq_nonneg _)
    unfold Branch.loss Branch.raw at *
    linarith only [hn,e]
  · have e := Slope.replacement (X:=-D z) (by norm_num [W] : 0 ≤ W)
      (show -m z ≤ W by linarith [hm.1]) hu ho.gaps.2 hy
    have hn : 0 ≤ Branch.loss k W (D z) (max 0 (-m z)) + (max 0 (D z/2-k))^2 :=
      add_nonneg (le_max_left _ _) (sq_nonneg _)
    rw [neg_neg] at e
    unfold Branch.loss Branch.raw at *
    linarith only [hn,e]

#print axioms total_bound
#print axioms replace
end AppendixD.Gap
