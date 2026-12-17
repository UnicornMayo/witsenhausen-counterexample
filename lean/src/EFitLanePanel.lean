import EFitLaneQuick
import EHCCharts

/-! Reuse the nineteen certified heat panels. The comparison
checks the two actual panel arguments for every call. -/
noncomputable section
namespace AppendixE.Lane
open Fit.Code
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

def Page.cached (p : Page) : Special :=
  ⟨p.access,fun k a b => p.chart.heatPanel (p.pick a b) k a b⟩
def Page.panelReport (p : Page) (f : Face) :=
  p.chart.quickReport p.guides p.cached f
def Page.panel (p : Page) (f : Face) :=
  (p.panelReport f).check p.chart f

variable {p : Page} {f : Face} {x y : ℝ}
theorem Page.cached_safe (hp : p.valid) (x y : ℝ) : p.cached.Safe p.chart x y :=
  ⟨(p.safe hp x y).lift,fun _ _ _ _ hd _ hl => hd.heatPanel hl _ _⟩

theorem Page.panel_fits (hp : p.valid) (hc : p.panel f)
    (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) :
    Fit.Compare.Fits tolerance f x y :=
  Report.fits (p.chart.quickReport_valid hx hy (p.cached_safe hp x y) p.guides f) hc

theorem panel_valid {P : Face → Page} (h : ∀ f, (P f).valid)
    (hc : ∀ f, (P f).panel f) : GaussianComparison :=
  fun f _ hx _ hy => Page.panel_fits (h f) (hc f) hx hy

def Special.panels (F : Format) (pick : Model → Model → ℕ) : Special :=
  ⟨fun _ _ => none,fun k a b => F.heatPanel (pick a b) k a b⟩
theorem Special.panels_safe (F : Format) (pick : Model → Model → ℕ) (x y : ℝ) :
    (Special.panels F pick).Safe F x y :=
  ⟨fun _ _ _ _ => Format.Valid.fail,fun _ _ _ _ hd _ hl => hd.heatPanel hl _ _⟩

#print axioms panel_valid
end AppendixE.Lane
