import EFitLaneNode
import ELaneShift
import EUnit

/-! A packed interpreter for the two chart programs. It accepts
arbitrary grids and center indices as hints. The proof below
validates every scalar operation, including the Gaussian integral.
The two independent heat and lifting routines are parameters. -/
noncomputable section
namespace AppendixE.Lane
open Sign Fit.Code Fit.Loop
set_option maxHeartbeats 3250000
set_option maxRecDepth 10000

def Format.momentNode (F : Format) (g : Guides) (j : ℕ) (a b c : Node) :=
  let h := g.mom a.ball b.ball c.ball
  node (F.moment a.ball b.ball c.ball j h.1 h.2)

def Format.machine (F : Format) (g : Guides) (s : Special) : Machine Node :=
  ⟨F.start,F.unary g s,F.binary g s,F.momentNode g⟩

def Format.run (F : Format) (g : Guides) (s : Special) (e : Expr) :=
  ((F.machine g s).run e).ball

variable {F : Format} {x y : ℝ} {s : Special}

theorem Format.machine_valid (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit)
    (hs : s.Safe F x y) (g : Guides) :
    (F.machine g s).Sound (F.Accept x y) x y := by
  refine ⟨Format.Accept.start hx hy,F.unary_valid g hs,F.binary_valid g hs,?_⟩
  intro i a b c z w d ha hb hc
  exact (ha.1.moment hb.1 hc.1 i _ _).packNode

theorem Format.run_valid (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit)
    (hs : s.Safe F x y) (g : Guides) (e : Expr) :
    F.Valid x y (F.run g s e) (eval x y e) :=
  ((F.machine_valid hx hy hs g).run e).1

structure Report where
  first : Model
  middle : Model
  cost : Model

def Format.report (F : Format) (g : Guides) (s : Special) (f : Face) : Report :=
  ⟨F.run g s (values f).g₀, F.run g s (values f).g₁, F.run g s (price f)⟩

def Report.Valid (r : Report) (F : Format) (f : Face) (x y : ℝ) :=
  let e := Fit.Compare.edge f x y
  let a := Fit.Compare.triple f x y
  let v := Fit.Compare.evaluate e f a
  F.Valid x y r.first (v.g 0) ∧ F.Valid x y r.middle (v.g 1) ∧
    F.Valid x y r.cost (Fit.Compare.score e f a)

theorem Format.report_valid (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit)
    (hs : s.Safe F x y) (g : Guides) (f : Face) :
    (F.report g s f).Valid F f x y := by
  have h₀ := F.run_valid hx hy hs g (values f).g₀
  have h₁ := F.run_valid hx hy hs g (values f).g₁
  have h₂ := F.run_valid hx hy hs g (price f)
  rw [Values.g₀_real,values_real] at h₀
  rw [Values.g₁_real,values_real] at h₁
  rw [price_real] at h₂
  exact ⟨h₀,h₁,h₂⟩

#print axioms Format.run_valid
#print axioms Format.report_valid
end AppendixE.Lane
