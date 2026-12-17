import FChebRec
import EFitInt

/-! Exact compatibility with the integer grids of the Appendix E
comparison. Every list entry maps to its own frequency. There is no
interval error or discretization in this conversion. -/
noncomputable section
namespace AppendixF.Cheb
open AppendixE AppendixE.Sign
set_option maxHeartbeats 1200000

def row (i j : ℕ) : Z → Coeff
  | [] => 0
  | w :: t => Finsupp.single (i,j) (w:ℝ) + row (i+1) j t

def grid (j : ℕ) : Grid → Coeff
  | [] => 0
  | r :: t => row 0 j r + grid (j+1) t

def ofGrid (p : Grid) (D : ℝ) := D⁻¹ • grid 0 p

theorem row_vanish (i j : ℕ) (r : Z) (k : Mode) (h : k.1 < i ∨ k.2 ≠ j) :
    row i j r k = 0 := by
  induction r generalizing i with
  | nil => simp [row]
  | cons w t ih =>
    have hi : (i,j) ≠ k := by
      rintro rfl
      simp at h
    simp only [row,Finsupp.add_apply,Finsupp.single_apply,ite_eq_right hi,zero_add]
    exact ih (i+1) (h.imp_left fun ht => Nat.lt_succ_of_lt ht)

theorem grid_vanish (j : ℕ) (p : Grid) (k : Mode) (h : k.2 < j) :
    grid j p k = 0 := by
  induction p generalizing j with
  | nil => simp [grid]
  | cons r t ih =>
    rw [grid,Finsupp.add_apply,row_vanish _ _ _ _ (Or.inr h.ne),
      ih _ (Nat.lt_succ_of_lt h),zero_add]

theorem row_eval (i j : ℕ) (r : Z) (x y : ℝ) :
    eval (row i j r) x y = series x i r * AppendixE.Cheb.T j y := by
  induction r generalizing i with
  | nil => simp [row,eval_zero,series]
  | cons w t ih =>
    rw [row,eval_add,eval_single,ih,series,add_mul]

theorem grid_eval (j : ℕ) (p : Grid) (x y : ℝ) :
    eval (grid j p) x y = surface x y j p := by
  induction p generalizing j with
  | nil => simp [grid,eval_zero,surface]
  | cons r t ih => rw [grid,eval_add,row_eval,ih,surface]

theorem row_size (i j : ℕ) (r : Z) :
    size (row i j r) = (Exact.norm r:ℝ) := by
  induction r generalizing i with
  | nil => simp [row,size_zero,Exact.norm]
  | cons w t ih =>
    have hs (k : Mode) : Finsupp.single (i,j) (w:ℝ) k = 0 ∨ row (i+1) j t k = 0 := by
      by_cases he : (i,j) = k
      · subst k
        exact Or.inr (row_vanish _ _ _ _ (Or.inl (Nat.lt_succ_self i)))
      exact Or.inl (by rw [Finsupp.single_apply,ite_eq_right he])
    rw [row,size_add_eq hs,size_single,ih]
    simp only [Exact.norm,List.map_cons,List.sum_cons,Nat.cast_add]
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem grid_size (j : ℕ) (p : Grid) :
    size (grid j p) = (Exact.tailError p []:ℝ) := by
  induction p generalizing j with
  | nil => simp [grid,size_zero,Exact.tailError]
  | cons r t ih =>
    have hs (k : Mode) : row 0 j r k = 0 ∨ grid (j+1) t k = 0 := by
      by_cases he : k.2 = j
      · exact Or.inr (grid_vanish _ _ _ (by omega))
      exact Or.inl (row_vanish _ _ _ _ (Or.inr he))
    rw [grid,size_add_eq hs,row_size,ih,Exact.tailError,Nat.cast_add]

theorem ofGrid_eval (p : Grid) (D x y : ℝ) :
    eval (ofGrid p D) x y = Fit.Ball.value p D x y := by
  rw [ofGrid,eval_smul,grid_eval,Fit.Ball.value,div_eq_inv_mul]

theorem ofGrid_size (p : Grid) {D : ℝ} (hD : 0 < D) :
    size (ofGrid p D) = Fit.Ball.size p D := by
  rw [ofGrid,size_smul,grid_size,abs_of_pos (inv_pos.mpr hD),Fit.Ball.size,div_eq_inv_mul]

theorem grid_rec (p q : Grid) {D : ℝ} (hD : 0 < D) :
    Tail.Rec (fun j => size (expansion (ofGrid p D) (ofGrid q D) j))
      (Fit.Ball.size p D) (Fit.Ball.size q D) := by
  rw [← ofGrid_size p hD,← ofGrid_size q hD]
  exact expansion_rec _ _

#print axioms ofGrid_eval
#print axioms ofGrid_size
#print axioms grid_rec
end AppendixF.Cheb
