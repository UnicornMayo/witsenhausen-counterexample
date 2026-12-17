import EHCMid0
import EHCMid1
import EHCMid2
import EHCMid3

/-! Distinct scalar calls in order of first use. The index vector
restores repeats in the comparison and reference computations. -/
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000


def expRows := mid0 ++ mid1 ++ mid2 ++ mid3
def order : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 2, 7, 8, 9, 10, 11, 7, 12, 13, 14, 15, 16, 12, 17, 18, 19, 20, 21, 22, 23, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 26, 27, 28, 29, 30, 26, 31, 32, 33, 34, 35, 31, 36, 37, 38, 39, 40, 36, 41, 42, 43, 44, 45, 46, 47, 48, 0, 0, 49, 50, 0, 0, 0, 0, 51, 52, 0, 0, 53, 54, 55, 56, 57, 58, 50, 52, 59, 60, 61, 62, 63, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 65, 66, 67, 68, 69, 65, 70, 71, 72, 73, 74, 70, 75, 76, 77, 78, 79, 75, 80, 81, 82, 83, 84, 85, 86, 87, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88, 89, 90, 91, 92, 93, 89, 94, 95, 96, 97, 98, 94, 99, 100, 101, 102, 103, 99, 104, 105, 106, 107, 108, 109, 110, 111, 0, 0, 112, 113, 0, 0, 0, 0, 114, 115, 0, 0, 116, 117, 118, 119, 120, 121, 112, 115, 122, 123, 124, 125, 126, 124, 0, 0, 112, 113, 0, 0, 0, 0, 114, 115, 0, 0, 127, 128, 129, 130, 131, 132, 112, 115, 122, 123, 133, 125, 126, 133]

theorem exp_count : expRows.length=134 ∧ order.length=226 ∧
    (order.all fun i => decide (i < expRows.length))=true := by decide +kernel

theorem exp_covered : expRows.all accepted=true := by
  simp [expRows,List.all_append,accept0,accept1,accept2,accept3]

theorem exp_checked {p : ℤ × R} (hp : p ∈ expRows) : Hit p.2 (Real.exp (val p.1)) :=
  accepted_exp (List.all_eq_true.mp exp_covered p hp)

theorem exp_call (i : ℕ) (hi : i < order.length) :
    ∃ p : ℤ × R, expRows[order[i]]? = some p ∧ Hit p.2 (Real.exp (val p.1)) := by
  have h : order[i] < expRows.length := of_decide_eq_true <|
    List.all_eq_true.mp exp_count.2.2 _ (List.getElem_mem hi)
  exact ⟨expRows[order[i]],List.getElem?_eq_getElem h,exp_checked (List.getElem_mem h)⟩

#print axioms exp_checked
#print axioms exp_call
end AppendixE.Series.Numeric
