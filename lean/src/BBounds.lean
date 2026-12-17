import BSix
import BWall
import BMid

/-! Binary bounds for the Bellman comparison and separation of risk centers. -/
noncomputable section
namespace AppendixB
open AppendixA

theorem one_wall {d : ℝ} (h : 2 ≤ |d|) :
    min 0.82 (1.984 - 0.36*|d|) < pair (fun _ => 1) d := by
  rcases le_total |d| 3.75 with hu|hl
  · exact (wall₁ h hu).trans_le (interval₁ h hu)
  rcases le_total |d| 5.86 with hu|ht
  · exact (wall₂ hl hu).trans_le (interval₂ hl hu)
  exact (lt_of_le_of_lt (min_le_right _ _) (by linarith : 1.984-0.36*|d| < 0)).trans_le
    (pair_nonneg Trial.equal.pos d)

theorem weighted_wall {d : ℝ} (h : 3.75 ≤ |d|) :
    2.30-0.36*|d| < pair (fun y => 6*mask y) d := by
  rcases le_total |d| 5.2 with hu|hl
  · exact (wall₃ h hu).trans_le (interval₃ h hu)
  rcases le_total |d| 5.7 with hu|hm
  · exact (wall₄ hl hu).trans_le (interval₄ hl hu)
  rcases le_total |d| 6.4 with hu|ht
  · exact (wall₅ hm hu).trans_le (interval₅ hm hu)
  exact (lt_of_le_of_lt le_rfl (by linarith : 2.30-0.36*|d| < 0)).trans_le
    (pair_nonneg Trial.weighted.pos d)

theorem distant_quadratic {d : ℝ} (h : 4.2 ≤ |d|) :
    0.34 + 0.04*|d| * (4.4-|d|) < pair (fun _ => 1) d := by
  rcases le_total |d| 5.86 with hu|hl
  · exact (quad₂ h hu).trans_le (interval₂ (by linarith) hu)
  apply lt_of_lt_of_le _ (pair_nonneg Trial.equal.pos d)
  nlinarith [sq_nonneg (|d|-5.86)]

theorem wall_near {d : ℝ} (hl : 1.5 ≤ |d|) (hu : |d| ≤ 3.6) :
    0.688 < pair (fun _ => 1) d := by
  rcases le_total |d| 2 with h|h
  · exact short_wall hl h
  exact lt_of_le_of_lt (le_min (by norm_num) (by linarith)) (one_wall h)

theorem wall_middle {d : ℝ} (hl : 3.6 ≤ |d|) (hu : |d| ≤ 4.2) :
    0.476 < pair (fun _ => 1) d := by
  rcases le_total |d| 4.18 with h|h
  · exact lt_of_le_of_lt (le_min (by norm_num) (by linarith)) (one_wall (d:=d) (by linarith))
  exact mid_edge h hu

theorem wall_initial {d : ℝ} (hl : 1.8 ≤ |d|) (hu : |d| ≤ 97/30) :
    0.82 < pair (fun _ => 1) d := by
  rcases le_total |d| 2 with h|h
  · exact short_wall' hl h
  exact lt_of_le_of_lt (le_min le_rfl (by linarith)) (one_wall h)

#print axioms one_wall
#print axioms weighted_wall
#print axioms distant_quadratic
#print axioms wall_near
#print axioms wall_middle
#print axioms wall_initial
end AppendixB
