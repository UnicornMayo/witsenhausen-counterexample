import GraphSound
import LongCheck

/-! Conversion to the exact long-edge branch in the executable graph. -/
namespace LongGrid
open Grid

theorem cells_ok {d : Data} {p : Rows} {f : Nat → Int} {rhs : Nat → Nat → Int}
    (h : check f rhs = true)
    (hf : ∀ i : Pos, f i.val = finish p i)
    (hr : ∀ (i : Pos) (n : Mark), rhs i.val n.val =
      pot p (mirror (i,n)) - fee d (mirror (i,n)) - right d (i,n) + empty)
    (i j : Pos) (hij : i.val + j.val + 200 ≤ 960) : cells d p i j = true := by
  have hl : i.val + j.val ≤ 760 := by omega
  have hl' : j.val + i.val ≤ 760 := by omega
  unfold cells
  split
  · rfl
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨hi,hj⟩|⟨hj,hi⟩)
    · rw [← hf, ← hf]
      exact long_price h hl hi hj
    · rw [← hf, ← hf, Int.add_comm (f i.val)]
      exact long_price h hl' hj hi
  · intro n _
    have h₁ := compare_rhs h hl n.isLt
    have h₂ := compare_rhs h hl' n.isLt
    rw [hr, hf] at h₁ h₂
    have h₃ := nonneg h hl
    rw [hf, hf] at h₃
    unfold demand
    exact ⟨by omega, by omega, h₃⟩

#print axioms cells_ok
end LongGrid

