import Leaf
import ProjectRaw

/-! Endpoint tests for all three thresholds on a projected rectangle.
The right side exchanges the roles of the first two comparisons.
-/
namespace Forest
open Project

def sides (B : Box) (P : Plane) (h : Nat) (t : Terms) :=
  endpoint B.a B.b B.l B.u h P.x0 P.x1 P.α t.q1 t.q2 t.q3 t.L1 t.L2 t.L3 &&
  endpoint B.c B.d B.r B.v h P.y0 P.y1 P.β t.q2 t.q1 t.q3 t.R2 t.R1 t.R3

def endTest (B : Box) (P : Plane) :=
  sides B P P.h P.t && (if 0 < P.low then sides B P 0 (terms (Low P.low)) else true)

def rawSides (B : Box) (v h z : Nat) :=
  let P := plane v
  rawEnd B.a B.b B.l B.u h P.x0 P.x1 (lane v 10)
    (lane z 0) (lane z 1) (lane z 2) (lane z 3) (lane z 4) (lane z 5) &&
  rawEnd B.c B.d B.r B.v h P.y0 P.y1 (lane v 11)
    (lane z 1) (lane z 0) (lane z 2) (lane z 7) (lane z 6) (lane z 8)

def endChecks (i : Nat) :=
  call (Domains i) fun b => call (Planes i) fun v =>
    let B := decode b
    let P := plane v
    rawSides B v P.h v && (if 0 < P.low then rawSides B v 0 (Low P.low) else true)

theorem rawSides_eq (B : Box) (v h z : Nat) :
    rawSides B v h z = sides B (plane v) h (terms z) := by
  simp only [rawSides,rawEnd_eq]
  rfl

theorem endChecks_eq (i : Nat) : endChecks i = onLeaf endTest i := by
  simp only [endChecks,call_eq,rawSides_eq,onLeaf_eq,endTest]
  rfl
end Forest
