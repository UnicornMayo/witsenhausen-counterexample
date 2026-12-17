import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Proposition 5.2. Grouping the two contributions at each interior switch
leaves precisely the two exterior endpoints, also for a single group. -/
namespace MainPaper.Local

theorem endpoint_sum {n : ℕ} (L R : Fin (n+1) → ℝ) :
    (∑ i, (L i + R i)) =
      (∑ i : Fin n, (R i.castSucc + L i.succ)) + L 0 + R (Fin.last n) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Fin.sum_univ_succ L, Fin.sum_univ_castSucc R]
  ring

theorem aggregate {n : ℕ} (L R C η : Fin (n+1) → ℝ) {J JI J₀ η₀ m l r : ℝ}
    (hcost : JI ≤ J) (hI : J₀ * m + (∑ i, C i) - η₀ ≤ JI) (hm : m = 1-l-r)
    (hc : ∀ i, L i + R i - η i ≤ C i) :
    J₀ + (∑ i : Fin n, (R i.castSucc + L i.succ)) + L 0 + R (Fin.last n)
        - J₀ * (l+r) - (η₀ + ∑ i, η i) ≤ J := by
  calc
    _ = J₀ * m + (∑ i, (L i + R i - η i)) - η₀ := by
      rw [hm, Finset.sum_sub_distrib, endpoint_sum]
      ring
    _ ≤ J₀ * m + (∑ i, C i) - η₀ :=
      sub_le_sub (add_le_add le_rfl (Finset.sum_le_sum fun i _ => hc i)) le_rfl
    _ ≤ J := hI.trans hcost

#print axioms endpoint_sum
#print axioms aggregate
end MainPaper.Local
