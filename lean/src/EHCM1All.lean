import EHCM1LeftMass
import EHCM1LeftStrip
import EHCM1LeftFull
import EHCM1RightMass
import EHCM1RightStrip
import EHCM1RightFull
import EHCM1Last
namespace AppendixE.Lane.Window1
set_option maxHeartbeats 250000000
set_option maxRecDepth 62000

theorem checkedCells : ∀ c ∈ cells, c.check p = true := by
  apply List.all_eq_true.mp
  have v0 := checkedLeftMass
  have v1 := checkedLeftStrip
  have v2 := checkedLeftFull
  have v3 := checkedRightMass
  have v4 := checkedRightStrip
  have v5 := checkedRightFull
  have v6 := checkedLast
  unfold test at v0 v1 v2 v3 v4 v5 v6
  simp only [cells,List.all_append,v0,v1,v2,v3,v4,v5,v6,Bool.and_true]
#print axioms checkedCells
theorem fits (hp : p.valid) (ho : output) {x y : ℝ}
    (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) :
    Fit.Compare.Fits tolerance f x y :=
  Page.memo_fits (p:=p) (f:=f) (cells:=cells) hp ho checkedCells hx hy

#print axioms fits
end AppendixE.Lane.Window1
