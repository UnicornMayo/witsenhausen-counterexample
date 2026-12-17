import EHCM1LeftFull
import EFitMemoFaces2

/-! These moments refer to the same position and nominal interval in
both outer calculations. The terminal rate does not enter the formula. -/
namespace AppendixE.Lane.Window2
set_option maxHeartbeats 2000000
set_option maxRecDepth 60000

theorem sameLeftFull : leftFull = Window1.leftFull := rfl

theorem checkedLeftFull {x y : ℝ} (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) :
    ∀ c ∈ leftFull, c.Valid p.chart x y := by
  rw [sameLeftFull,show p.chart=Window1.p.chart from rfl]
  have hh : ∀ c ∈ Window1.leftFull, c.check Window1.p = true :=
    List.all_eq_true.mp Window1.checkedLeftFull
  exact fun c hc => Memo.checked (hh c hc) hx hy

#print axioms checkedLeftFull
end AppendixE.Lane.Window2
