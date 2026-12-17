import EHCBind4
import EHCBind5
import EHCBind6

/-! The heat derivatives on the full comparison domains. Each
output is enclosed by an explicit polynomial and an integer radius.
The two rates on the outer rectangle use different log-ratio data. -/
noncomputable section
namespace AppendixE.Lane.Chart
open Fit
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

def comparison : Face → Panel
  | .inner => panel08
  | .outer => panel17
  | .terminal => panel18

theorem bivariate (f : Face) {x y : ℝ} (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit)
    {k : ℕ} (hk : k < 6) :
    ((comparison f).out k).In (comparison f).F x y
      (Series.heat (Compare.edge f x y).d
        (Compare.logOdds (Compare.edge f x y) (Compare.triple f x y)) k) := by
  cases f with
  | inner => exact Panel.actual proved08 binding4 hx hy hk
  | outer => exact Panel.actual proved17 binding5 hx hy hk
  | terminal => exact Panel.actual proved18 binding6 hx hy hk

theorem physical {e : Edge} (he : Physical e) {f : Face} (hf : f.Valid e)
    {k : ℕ} (hk : k < 6) :
    ((comparison f).out k).In (comparison f).F (f.X e.z) e.Y
      (Series.heat e.d (Odds.logRatio (Price.reference e (Price.witness e f) f)) k) := by
  have h := bivariate f (Face.domain hf) he.1.band hk
  rw [Compare.triple_eq he.1 hf,Compare.edge_eq he.1 hf,Compare.cuts_eq] at h
  rw [←Compare.log_eq (Price.witness_valid he.1 hf)]
  exact h

theorem oriented {e : Edge} (he : Physical e) {f : Face} (hf : f.Valid e)
    {k : ℕ} (hk : k < 6) :
    ((comparison f).out k).In (comparison f).F (f.X e.z) e.Y
      (Heat.heat e.d k (Odds.logRatio (Price.reference e (Price.witness e f) f))) := by
  have hd : 0 < e.d := by linarith only [he.1.within.gap.1]
  rw [←Heat.heat_eq hd _ (show k ≤ 5 by omega)]
  exact physical he hf hk

#print axioms bivariate
#print axioms physical
#print axioms oriented
end AppendixE.Lane.Chart
