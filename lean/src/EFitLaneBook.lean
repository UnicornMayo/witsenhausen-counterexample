import EFitLaneQuick
import EBook

/-! The same shared chart coordinate is used by all ten output rows. -/
noncomputable section
namespace AppendixE.Lane
open Fit.Code
set_option maxHeartbeats 2800000

def Book.fastVerify (B : Book) (i : ℕ) :=
  let t := B.line i
  let a := B.line 0
  decide (B.f.k = 92 ∧ 0<t.width ∧ t.width=a.width ∧ t.center=a.center) &&
    B.f.near (B.f.fast B.g (Special.direct B.f B.pick) (reference (a.arg B.f) (B.field i)))
      [t.p] t.error

theorem Book.fast_valid_at {B : Book} {i : ℕ} (h : B.fastVerify i) : (B.entry i).Valid 92 := by
  simp only [fastVerify,Bool.and_eq_true,decide_eq_true_eq] at h
  change (B.line i).Valid 92 (B.field i)
  rw [←h.1.1]
  apply Line.quick_checked (F:=B.f) (g:=B.g) (pick:=B.pick) h.1.2.1
  have ha : (B.line i).arg B.f = (B.line 0).arg B.f := by
    rw [Line.arg,Line.arg,h.1.2.2.1,h.1.2.2.2]
  rw [Line.quick,ha]
  exact h.2

theorem Book.fast_verified {B : Book} (h : (List.range 10).all B.fastVerify) : B.Valid := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact fast_valid_at (List.all_eq_true.mp h i hi)

#print axioms Book.fast_verified
end AppendixE.Lane
