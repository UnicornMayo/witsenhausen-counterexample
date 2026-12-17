import TiltSupport

/-!
# The actual source radii

For either draw of the mark, its own next knot (or the same label at
a terminal knot) is at least as high as the two interpolated marks.
The true radius dominates the rounded radius by monotonicity.
-/

namespace AppendixC.Source.Book
open Grid
noncomputable section

def nextLabel (n : ℕ) := if n == 24 || n == 37 then n else n+1

theorem next_mark {a b : Mark} (h : neighbors a b) : mark b.val ≤ mark (nextLabel a.val) := by
  unfold neighbors at h
  unfold nextLabel mark
  simp only [Bool.or_eq_true, beq_iff_eq]
  split_ifs <;> omega

theorem radius_le {n : Mark} {A : Bool} {m : ℝ}
    (hA : decide (n.val < 25) = A)
    (hm : m ≤ (mark (nextLabel n.val) : ℝ)/200) :
    (radius n.val : ℝ)/360 ≤
      min 5 (((if A then max 1.864 (2.30-6*m) else 1.984-m)-0.34)/0.36) := by
  have hr : (radius n.val : ℝ) ≤ 1800 := by exact_mod_cast (Split.radii n).2
  refine le_min (by linarith) ?_
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 0.36)).mpr
  let j := mark (nextLabel n.val)
  change m ≤ (j:ℝ)/200 at hm
  by_cases hn : n.val < 25
  · have h : A = true := hA.symm.trans (decide_eq_true hn)
    rw [h, ite_eq_left rfl]
    have hw : (radius n.val : ℝ) ≤ max 1524 (1960-30*(j:ℝ)) := by
      have h₁ : radius n.val ≤ max 1524 (1960-30*j) := by
        simp only [radius, ite_eq_left hn]
        exact min_le_right _ _
      exact_mod_cast h₁
    rcases le_max_iff.mp hw with hw|hw
    · linarith only [hw, le_max_left (1.864:ℝ) (2.30-6*m)]
    · linarith only [hw, hm, le_max_right (1.864:ℝ) (2.30-6*m)]
  · have h : A = false := hA.symm.trans (decide_eq_false hn)
    rw [h, ite_eq_right (by decide)]
    have he : radius n.val = 1644-5*j := by simp only [radius, ite_eq_right hn]; rfl
    rw [he]
    push_cast
    linarith only [hm]

variable {I : Type*} [Fintype I] (B : Book I)

def trueR (i : I) :=
  min 5 (((if (B.A i).mask then max 1.864 (2.30 - 6*B.trueMark i)
    else 1.984 - B.trueMark i)-0.34)/0.36)

theorem trueMark_le (i : I) (b : Bool) :
    B.trueMark i ≤ (mark (nextLabel (B.u i b).val) : ℝ)/200 := by
  have hh (c : Bool) : neighbors (B.u i b) (B.u i c) := by
    cases b <;> cases c
    · unfold neighbors; omega
    · exact B.knots i
    · exact neighbors.symm (B.knots i)
    · unfold neighbors; omega
  have hm (c : Bool) : errMark (B.u i c) ≤ (mark (nextLabel (B.u i b).val) : ℝ)/200 :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr (next_mark (hh c))) (by norm_num)
  unfold trueMark
  linarith only [mul_le_mul_of_nonneg_left (hm false) (sub_nonneg.mpr (B.hτ i).2),
    mul_le_mul_of_nonneg_left (hm true) (B.hτ i).1]

theorem drawnR_le (o : B.Outcome) (i : I) : B.drawnR o i ≤ B.trueR i :=
  radius_le (B.types i (o.2 i)) (B.trueMark_le i (o.2 i))

theorem trueR_bounds (i : I) : 3.62 ≤ B.trueR i ∧ B.trueR i ≤ 5 := by
  refine ⟨?_, min_le_left _ _⟩
  let o : B.Outcome := (⟨0, B.cuts.bot⟩, fun _ => false)
  have hh : 1304 ≤ (radius (B.labels i o.2).val : ℝ) := by
    exact_mod_cast (Split.radii (B.labels i o.2)).1
  refine le_trans ?_ (B.drawnR_le o i)
  unfold drawnR
  linarith only [hh]

end
end AppendixC.Source.Book

