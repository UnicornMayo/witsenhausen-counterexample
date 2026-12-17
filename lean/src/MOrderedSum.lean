import MOrderedBase

/-! The double telescoping identity does not require strictly positive
weights, nor does it require the target values to be ordered. -/
noncomputable section
namespace MainPaper.Ordered
open Finset
set_option maxHeartbeats 1400000

theorem empty (w g : ℕ → ℝ) {i j : ℕ} (h : j ≤ i) : R w g i j = 0 := by
  simp [R,Ico_eq_empty (not_lt.mpr h),best,loss]

theorem singleton (w g : ℕ → ℝ) (i : ℕ) : R w g i (i+1) = 0 := by
  rw [R,Nat.Ico_succ_singleton]
  by_cases h : w i = 0
  · simp [best,loss,h]
  simp [best,loss,mean,mass,mul_div_cancel_left₀ _ h]

theorem column (w g : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ range j, Γ w g i j = R w g 0 (j+1)-R w g 0 j := by
  have h := sum_range_sub' (fun i => R w g i (j+1)-R w g i j) j
  simpa only [Γ,singleton,empty w g (le_refl j),sub_zero] using h

theorem telescope (w g : ℕ → ℝ) (n : ℕ) :
    best w g (range n) = ∑ j ∈ range n, ∑ i ∈ range j, Γ w g i j := by
  simp_rw [column]
  have h := sum_range_sub (R w g 0) n
  rw [empty w g (le_refl 0),sub_zero,R,Nat.Ico_zero_eq_range] at h
  exact h.symm

theorem middle_range {n i j : ℕ} {w g : ℕ → ℝ}
    (hw : ∀ k < n, 0 ≤ w k) (hg : ∀ l r, l ≤ r → r < n → g l ≤ g r)
    (hj : j < n) (h : 0 < mass w (Ico (i+1) j)) :
    g i ≤ mean w g (Ico (i+1) j) ∧ mean w g (Ico (i+1) j) ≤ g j := by
  unfold mean
  rw [le_div_iff₀ h,div_le_iff₀ h]
  unfold mass
  rw [mul_sum,mul_sum]
  constructor
  · refine sum_le_sum fun k hk => ?_
    obtain ⟨a,b⟩ := mem_Ico.mp hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hg i k (by omega) (by omega)) (hw _ (by omega))
  refine sum_le_sum fun k hk => ?_
  obtain ⟨_,b⟩ := mem_Ico.mp hk
  rw [mul_comm (g j)]
  exact mul_le_mul_of_nonneg_left (hg k j b.le hj) (hw _ (by omega))

def replace (g : ℕ → ℝ) (i j : ℕ) (h : ℝ) (k : ℕ) :=
  if i < k ∧ k < j then h else g k

theorem replace_order {g : ℕ → ℝ} {n i j : ℕ} {h : ℝ}
    (hg : ∀ l r, l ≤ r → r < n → g l ≤ g r) (hj : j < n)
    (hx : g i ≤ h) (hy : h ≤ g j) :
    ∀ l r, l ≤ r → r < n → replace g i j h l ≤ replace g i j h r := by
  intro l r a b
  unfold replace
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · exact hy.trans (hg j r (by omega) b)
  · exact (hg l i (by omega) (by omega)).trans hx
  · exact hg l r a b

theorem replace_mean {w g : ℕ → ℝ} {i j : ℕ} {h : ℝ}
    (hm : mass w (Ico (i+1) j) ≠ 0) :
    mean w (replace g i j h) (Ico (i+1) j) = h := by
  have he : ∑ k ∈ Ico (i+1) j, w k * replace g i j h k = mass w (Ico (i+1) j)*h := by
    rw [mass,sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hi := mem_Ico.mp hk
    rw [replace,ite_eq_left (by omega)]
  rw [mean,he,mul_div_cancel_left₀ _ hm]

#print axioms telescope
#print axioms replace_order
end MainPaper.Ordered
