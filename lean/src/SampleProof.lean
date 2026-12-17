import SampleAngles
import SampleThreshold

namespace SampleNat
attribute [local irreducible] BinaryBox.grow BinaryBox.lower lower eighty

lemma lower_neg (p m b : ℕ) (hb : 0 < b) :
    BinaryBox.lower (-(((p:ℚ)-m)/b)) = (lower m p b:ℚ)/scale := by
  rw [← neg_div, neg_sub, lower_eq _ _ _ hb]

lemma check_iff (A : Bool) (d y : ℚ) (a : ℤ) :
    BinaryBox.check A d y a = true ↔
    valid A (BinaryBox.lower (-(BinaryBox.damp d y + (d/2+y)^2/2)))
      (BinaryBox.lower (-(BinaryBox.damp d y + 5 - (d/2+y)^2/2)))
      (BinaryBox.lower (BinaryBox.damp d y + (d/2+y)^2/2))
      (BinaryBox.lower (BinaryBox.damp d y + 5 - (d/2+y)^2/2))
      (BinaryBox.num d) a := by
  simp only [BinaryBox.check, decide_eq_true_eq, valid]

lemma row_sound {k q a b : ℕ} (hk : 72 ≤ k) (h : row k q a b = true) :
    BinaryBox.check true ((k:ℚ)/20) (((q:ℚ)-32)/12) a = true ∧
    BinaryBox.check false ((k:ℚ)/20) (((q:ℚ)-32)/12) b = true := by
  have hd := den_pos hk
  have hX : BinaryBox.damp ((k:ℚ)/20) (((q:ℚ)-32)/12) + ((k:ℚ)/20/2 + ((q:ℚ)-32)/12)^2/2 =
      (((damp k q+tSq k q:ℕ):ℚ)-(0:ℕ))/den k := by
    rw [Nat.cast_zero, sub_zero, X_eq hk]
  simp only [check_iff, hX, Z_eq hk, num_eq, lower_neg _ _ _ hd, lower_eq _ _ _ hd]
  unfold row at h
  exact test_valid (by decide : 0 < divisor) h

theorem audit_of (get : ℕ → ℕ → ℕ) (t : Grid.Rows)
    (hread : ∀ i j, Grid.readAt t i j = (get i j:ℤ))
    (h : ∀ i < 88, block get i = true) : BinaryBox.audit t = true := by
  simp only [BinaryBox.audit, List.all_eq_true, List.mem_range]
  intro i hi j hj q hq
  have H := h i hi
  simp only [block, List.all_eq_true, List.mem_range] at H
  obtain ⟨h₁,h₂⟩ := row_sound (by omega) (H q hq)
  rw [hread, ← show ((i+72:ℕ):ℚ) = (i:ℚ)+72 by push_cast; rfl]
  rcases (by omega : j = 0 ∨ j = 1) with rfl|rfl
  · exact h₁
  · exact h₂

end SampleNat
