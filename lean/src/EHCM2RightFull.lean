import EHCM1RightFull
import EFitMemoFaces2

/-! These moments refer to the same position and nominal interval in
both outer calculations. The terminal rate does not enter the formula. -/
namespace AppendixE.Lane.Window2
set_option maxHeartbeats 2000000
set_option maxRecDepth 60000

theorem sameRightFull : rightFull = Window1.rightFull := rfl

theorem checkedRightFull {x y : ℝ} (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) :
    ∀ c ∈ rightFull, c.Valid p.chart x y := by
  rw [sameRightFull,show p.chart=Window1.p.chart from rfl]
  have hh : ∀ c ∈ Window1.rightFull, c.check Window1.p = true :=
    List.all_eq_true.mp Window1.checkedRightFull
  exact fun c hc => Memo.checked (hh c hc) hx hy

#print axioms checkedRightFull
end AppendixE.Lane.Window2
