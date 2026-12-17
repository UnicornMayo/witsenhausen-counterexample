import SourceWing
import SourceCheck

/-! Soundness of the Boolean row check for all positions and labels.
This covers the tail via the last price, including unreachable nodes. -/
namespace AppendixC.Source.Split
open Grid

lemma data_arm (t : Rows) (i : Pos) (n : Mark) :
    ((make t).atV (i,n)) = arm t i.val n.val := by
  simp [Data.atV,make,i.isLt,n.isLt]

lemma data_mass (t : Rows) (v : V) :
    (make t).mass v = massRight t v.1.val := by
  simp [Data.mass,make,v.1.isLt]

lemma source_row {t : Rows} (h : sourceOK (make t) = true) (i : Pos) (n : Mark) :
    rowOK (arm t i.val n.val).price = true := by
  have hi := List.all_eq_true.mp h i (List.mem_finRange _)
  rw [← data_arm]
  exact List.all_eq_true.mp hi n (List.mem_finRange _)

lemma row_spec {p : Row} (h : rowOK p = true) (u : ℕ) (hu : u ≤ 320) :
    -20000000 ≤ val p u ∧ val p u ≤ high ∧
    (u ≤ 15 → val p u ≤ 640000000) ∧ (269 ≤ u → 640000000 ≤ val p u) ∧
    (280 ≤ u → low ≤ val p u) ∧
    (15 ≤ u → u < 320 → val p u ≤ val p (u+1)) ∧ (u = 320 → val p u = high) := by
  have hq := List.all_eq_true.mp h u (List.mem_range.mpr (by omega))
  unfold priceOK at hq
  simp only [decide_eq_true_eq] at hq
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hq
  simp only [val,min_eq_left hu]
  refine ⟨h1,h2,h3,h4,h5,fun hl ht => ?_,h7⟩
  rw [min_eq_left (show u+1 ≤ 320 by omega)]
  exact h6 hl ht

lemma row_ordered {p : Row} (h : rowOK p = true) {i j : ℕ}
    (hi : 15 ≤ i) (hij : i ≤ j) : val p i ≤ val p j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply ih.trans
    by_cases hstep : j < 320
    · exact (row_spec h _ hstep.le).2.2.2.2.2.1 (hi.trans hj) hstep
    · simp only [val,min_eq_right (show 320 ≤ j by omega),
        min_eq_right (show 320 ≤ j+1 by omega),le_refl]

lemma row_good {p : Row} (h : rowOK p = true) : Good p := by
  have he : ∀ u, val p u = val p (min u 320) := fun u => by simp [val]
  constructor
  · intro u hu; exact (row_spec h u (by omega)).2.2.1 hu
  · intro u hu; rw [he u]; exact (row_spec h _ (min_le_right _ _)).2.2.2.1 (by omega)
  · exact fun _ _ => row_ordered h
  · intro u; rw [he u]; exact (row_spec h _ (min_le_right _ _)).2.1
  · exact (row_spec h 320 le_rfl).2.2.2.2.2.2 rfl

lemma cap_lookup {t : Rows} {i n : ℕ} (h : rowOK (arm t i n).price = true)
    (u : ℕ) : val (arm t i n).price u = nodeCap t i n u := by
  by_cases hu : u ≤ 320
  · exact arm_price t i n u hu
  · rw [(row_good h).tail (by omega),nodeCap,ite_eq_right hu]

theorem source_shape {t : Rows} (h : sourceOK (make t) = true) (i : Pos) (n : Mark) :
    Good (arm t i.val n.val).price ∧ Outside t i.val n.val ∧
      ∀ u, -20000000 ≤ nodeCap t i.val n.val u := by
  have hr := source_row h i n
  refine ⟨row_good hr, ?_, ?_⟩
  · intro u hu
    rw [← cap_lookup hr]
    by_cases ha : u ≤ 320
    · exact (row_spec hr u ha).2.2.2.2.1 hu
    rw [(row_good hr).tail (by omega)]
    decide
  · intro u
    rw [← cap_lookup hr]
    by_cases ha : u ≤ 320
    · exact (row_spec hr u ha).1
    rw [(row_good hr).tail (by omega)]
    decide

end AppendixC.Source.Split
