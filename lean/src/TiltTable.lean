import IntegerGrid

/-!
# Integer-only weight eligibility test

The binary transfer needs positive relative weights. It does not require the
lookup table to have been computed from integrals. This optional finite test
gives a separate route independent of the Gaussian provenance.
-/

namespace Grid

def col (t : Rows) (n i : Nat) := readAt t (n+1) i

def adjacentCheck (t : Rows) : Bool :=
  (List.range 38).all fun n => (List.range 481).all fun i =>
    let x := col t n i
    let y := col t n (i-1)
    decide (0 < x ∧ 20*x ≤ 21*y ∧ 20*y ≤ 21*x)

theorem adjacent_read {t : Rows} (ht : adjacentCheck t = true) (n : Mark)
    {i : Nat} (hi : i ≤ 480) :
    0 < col t n.val i ∧ 20*col t n.val i ≤ 21*col t n.val (i-1) ∧
      20*col t n.val (i-1) ≤ 21*col t n.val i := by
  simp only [adjacentCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at ht
  exact ht n.val n.isLt i (by omega)

theorem adjacent_col {t : Rows} (ht : adjacentCheck t = true) (n : Mark)
    {i j : Int} (hi : -480 ≤ i ∧ i ≤ 480) (hj : -480 ≤ j ∧ j ≤ 480)
    (hij : i ≤ j+1 ∧ j ≤ i+1) :
    0 < col t n.val i.natAbs ∧ 20 * col t n.val i.natAbs ≤ 21 * col t n.val j.natAbs := by
  have h1 := adjacent_read ht n (show i.natAbs ≤ 480 by omega)
  have h2 := adjacent_read ht n (show j.natAbs ≤ 480 by omega)
  refine ⟨h1.1, ?_⟩
  rcases (show i.natAbs = j.natAbs ∨ i.natAbs = j.natAbs - 1 ∨ j.natAbs = i.natAbs - 1 by omega) with h|h|h
  · rw [h]; omega
  · rw [h]; exact h2.2.2
  · rw [h]; exact h1.2.1

end Grid

