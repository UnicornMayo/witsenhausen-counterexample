import EHCM2LeftMass
import EHCM2LeftStrip
import EHCM2LeftFull
import EHCM2RightMass
import EHCM2RightStrip
import EHCM2RightFull
import EHCM2Last

/-! The two nominal interval tests are inherited from the zero-rate
outer face. All remaining tests use the terminal switch. -/
namespace AppendixE.Lane.Window2
open Fit.Code
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {x y : ℝ}
private theorem group {xs : List Memo} (h : test xs)
    (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) :
    ∀ c ∈ xs, c.Valid p.chart x y := by
  have hh : ∀ c ∈ xs, c.check p = true := List.all_eq_true.mp h
  exact fun c hc => Memo.checked (hh c hc) hx hy

theorem checkedCells (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) :
    ∀ c ∈ cells, c.Valid p.chart x y := by
  intro c hc
  have a := group checkedLeftMass hx hy c
  have b := group checkedLeftStrip hx hy c
  have d₀ := checkedLeftFull hx hy c
  have e := group checkedRightMass hx hy c
  have g := group checkedRightStrip hx hy c
  have h := checkedRightFull hx hy c
  have k := group checkedLast hx hy c
  simp only [cells,List.mem_append] at hc
  tauto

theorem fits (hp : p.valid) (ho : output)
    (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) :
    Fit.Compare.Fits tolerance f x y := by
  have ht := checkedCells hx hy
  have h₀ := (p.memo_valid hp hx hy ht (values f).g₀).1
  have h₁ := (p.memo_valid hp hx hy ht (values f).g₁).1
  have h₂ := (p.memo_valid hp hx hy ht (price f)).1
  rw [Values.g₀_real,values_real] at h₀
  rw [Values.g₁_real,values_real] at h₁
  rw [price_real] at h₂
  exact Report.fits (r:=p.memoReport cells f) (F:=p.chart) ⟨h₀,h₁,h₂⟩ ho

#print axioms checkedCells
#print axioms fits
end AppendixE.Lane.Window2
