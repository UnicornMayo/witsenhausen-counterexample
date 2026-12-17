import TiltCharge
import SourceGeometry

/-! Full-line primitive source comparisons under the common draw. -/
namespace AppendixC.Source.Book
open Grid
noncomputable section

def siteCap (z x : ℝ) := 0.31 + (x-z)^2/25

def localTerm (A : Bool) (z m t x : ℝ) :=
  (x-z)^2/25 + (if A then WA t m else WC t m) -
    (2/25)*t*|x-z+(if A then tilt z else 0)|

def leftWing (l x : ℝ) := 0.34 + (max (x-l) 0)^2/25

def rightWing (r x : ℝ) := 0.34 + (max (r-x) 0)^2/25

def distanceTerm (l r x : ℝ) :=
  0.34 + (max (l-x) 0)^2/25 + (max (x-r) 0)^2/25

def extent (A : Bool) : ℝ := if A then 0.46 else 1.80

variable {I : Type*} [Fintype I] (B : Book I)

def drawnZ (o : B.Outcome) (i : I) : ℝ :=
  ((B.A i).draw (B.threshold o.1) : ℝ)/20

def drawnM (o : B.Outcome) (i : I) : ℝ := errMark (B.labels i o.2)

def drawnR (o : B.Outcome) (i : I) : ℝ := (radius (B.labels i o.2).val : ℝ)/360

def lowEdge (o : B.Outcome) (e : I × I) : Prop :=
  let k := Grid.sep (B.vertex o e.1) (mirror (B.vertex o e.2))
  radius (B.labels e.1 o.2).val + radius (B.labels e.2 o.2).val + 200 <
    18*((k:ℤ)+1) ∨ 200 ≤ k

/-- A comparison for the true list. Both ends and every local term are
legitimate globally because retaining more candidates only lowers a minimum. -/
inductive TrueTerm (a b : I) (R : I → ℝ) : (ℝ → ℝ) → Prop where
  | cap : TrueTerm a b R (fun _ => 0.48)
  | site (i : I) : TrueTerm a b R (siteCap (B.A i).site)
  | marked (i : I) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ extent (B.A i).mask) :
      TrueTerm a b R (localTerm (B.A i).mask (B.A i).site (B.trueMark i) t)
  | left : TrueTerm a b R (leftWing ((B.A a).site - R a))
  | right : TrueTerm a b R (rightWing ((B.A b).site + R b))
  | gap (e : I × I) (he : e ∈ B.edges)
      (hl : R e.1 + R e.2 + 5/9 < (B.A e.2).site - (B.A e.1).site) :
      TrueTerm a b R (distanceTerm ((B.A e.1).site + R e.1) ((B.A e.2).site - R e.2))

inductive DrawTerm (a b : I) (o : B.Outcome) : (ℝ → ℝ) → Prop where
  | cap : DrawTerm a b o (fun _ => 0.48)
  | site (i : I) : DrawTerm a b o (siteCap (B.drawnZ o i))
  | marked (i : I) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ extent (B.A i).mask) :
      DrawTerm a b o (localTerm (B.A i).mask (B.drawnZ o i) (B.drawnM o i) t)
  | left : DrawTerm a b o (leftWing (B.drawnZ o a - B.drawnR o a))
  | right : DrawTerm a b o (rightWing (B.drawnZ o b + B.drawnR o b))
  | gap (e : I × I) (he : e ∈ B.edges) (hl : B.lowEdge o e) :
      DrawTerm a b o (distanceTerm (B.drawnZ o e.1 + B.drawnR o e.1)
        (B.drawnZ o e.2 - B.drawnR o e.2))

theorem drawn_sep (o : B.Outcome) (e : I × I) (he : e ∈ B.edges) :
    (Grid.sep (B.vertex o e.1) (mirror (B.vertex o e.2)) : ℝ)/20 =
      B.drawnZ o e.2 - B.drawnZ o e.1 := by
  have hg := GridSite.gap_mean _ _ (B.centered e.1) (B.centered e.2)
  have h₁ := admissible B.cuts.law hg ((B.A e.1).gap_adj (B.A e.2) B.threshold)
    (k := 72) (by norm_num; linarith only [B.sep e he]) o.1
  have hh := (B.A e.1).sep_eq (B.A e.2) (B.labels e.1 o.2) (B.labels e.2 o.2)
    (B.threshold o.1) (B.nonneg o.1) (by omega)
  unfold drawnZ vertex
  rw [← sub_div]
  exact congrArg (fun u : ℝ => u/20) (by exact_mod_cast hh)

theorem low_interval (o : B.Outcome) (e : I × I) (he : e ∈ B.edges) (hl : B.lowEdge o e) :
    B.drawnZ o e.1 + B.drawnR o e.1 ≤ B.drawnZ o e.2 - B.drawnR o e.2 := by
  have h := (low_separation (Split.radii _).2 (Split.radii _).2 hl).1
  rw [B.drawn_sep o e he] at h
  unfold drawnR
  linarith only [h]

end
end AppendixC.Source.Book

