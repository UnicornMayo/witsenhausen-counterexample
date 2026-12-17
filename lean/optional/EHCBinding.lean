import EHCPanel
import EFitLaneLine

/-! Connecting the two-variable heat tables to the actual comparison.
Only the integer checks of the two input polynomials occur here.
The six output functions already share one verified set of panels. -/
noncomputable section
namespace AppendixE.Lane.Chart
open Fit Fit.Code
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

def logExpression (f : Face) :=
  logOdds (source f) (distance f) (offset f)
def Panel.binding (p : Panel) (f : Face) (g : Guides) (pick : Model → Model → ℕ) : Bool :=
  let run := p.F.run g (Special.direct p.F pick)
  p.gap.test p.F (run (distance f)) &&
    p.logRatio.test p.F (run (logExpression f))

variable {p : Panel} {f : Face} {g : Guides} {pick : Model → Model → ℕ}
  {x y : ℝ} {k : ℕ}

theorem distance_eval (f : Face) (x y : ℝ) :
    eval x y (distance f) = (Compare.edge f x y).d := by
  rw [distance_real]
  simp only [Edge.d,Compare.edge,add_sub_cancel_left]

theorem log_eval (f : Face) (x y : ℝ) :
    eval x y (logExpression f) = Compare.logOdds (Compare.edge f x y) (Compare.triple f x y) := by
  rw [logExpression,logOdds_eval,source_real,distance_real,switches_real]
  rfl

theorem Panel.inputs (h : p.binding f g pick) (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) :
    p.gap.In p.F x y (Compare.edge f x y).d ∧
      p.logRatio.In p.F x y (Compare.logOdds (Compare.edge f x y) (Compare.triple f x y)) := by
  obtain ⟨hd,hl⟩ := Bool.and_eq_true _ _ |>.mp h
  have H := Format.run_valid hx hy (Special.direct_safe p.F pick x y) g
  rw [←distance_eval,←log_eval]
  exact ⟨Tube.checked (H _) hd,Tube.checked (H _) hl⟩

theorem Panel.actual (h : p.test) (v : p.binding f g pick)
    (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) (hk : k < 6) :
    (p.out k).In p.F x y
      (Series.heat (Compare.edge f x y).d
        (Compare.logOdds (Compare.edge f x y) (Compare.triple f x y)) k) := by
  obtain ⟨hd,hl⟩ := inputs v hx hy
  exact sound h hd hl hk

#print axioms Panel.actual
end AppendixE.Lane.Chart
