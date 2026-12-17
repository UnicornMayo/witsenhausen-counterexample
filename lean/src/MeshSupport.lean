import TiltTerms
import SourceApplied

/-!
# Source-mesh support under a global comparison

Each comparison need only be tested at the nodes against its own extension
over the whole line. A crossing of an endpoint inside a cell does not change
the sampled function in this argument. The same hat law works on every draw.
-/
namespace AppendixC.Source.Book
open MeasureTheory Grid

variable {I : Type*} [Fintype I] {B : Book I} {a b : I}

def NodeEnvelope (B : Book I) (a b : I) (node : B.Outcome → Node → ℤ) : Prop :=
  ∀ o f, B.DrawTerm a b o f → ∀ i : Node, (node o i : ℝ)/S ≤ f ((i.val:ℝ)/80)

theorem DrawTerm.mesh {o : B.Outcome} {f : ℝ → ℝ} (h : B.DrawTerm a b o f)
    (x : ℝ) (q : Law Node) (hq : Cell q (1/80) (fun i => (i.val:ℝ)/80 - x))
    (node : Node → ℤ) (hn : ∀ i, (node i:ℝ)/S ≤ f ((i.val:ℝ)/80)) :
    Support q (1/80) (f x) (fun i => (node i:ℝ)/S) := by
  cases h with
  | cap =>
    exact Support.constant (by norm_num) (fun i _ => hn i)
  | site j =>
    refine ⟨_, _, hq, avg_linear q hq.1 hq.1 (2*(x-B.drawnZ o j)/25) 0, ?_⟩
    intro i _
    apply (hn i).trans_eq
    unfold siteCap
    ring
  | marked j t ht _ =>
    let z := B.drawnZ o j
    let A := (B.A j).mask
    apply Support.local (m:=fun _ => 0) (z:=B.drawnM o j)
      (u:=x-z) (v:=x-z+(if A then tilt z else 0)) (t:=t) (s:=1)
      A hq (by simp [Law.avg]) ht le_rfl
    intro i _
    apply (hn i).trans_eq
    unfold localTerm
    rw [add_zero, one_mul, show x-z+((i.val:ℝ)/80-x) = (i.val:ℝ)/80-z by ring,
      show x-z+(if A then tilt z else 0)+((i.val:ℝ)/80-x) =
        (i.val:ℝ)/80-z+(if A then tilt z else 0) by ring]
  | left =>
    let l := B.drawnZ o a - B.drawnR o a
    apply Support.wing (c:=0.34) (u:=x-l) hq le_rfl
    intro i _
    rw [show x-l+((i.val:ℝ)/80-x) = (i.val:ℝ)/80-l by ring]
    exact hn i
  | right =>
    let r := B.drawnZ o b + B.drawnR o b
    apply Support.wing (c:=0.34) (u:=r-x) hq.neg le_rfl
    intro i _
    rw [show r-x+ -((i.val:ℝ)/80-x) = r-(i.val:ℝ)/80 by ring]
    exact hn i
  | gap e he hl =>
    let l := B.drawnZ o e.1 + B.drawnR o e.1
    let r := B.drawnZ o e.2 - B.drawnR o e.2
    have hle : l ≤ r := B.low_interval o e he hl
    apply Support.mesh_interval (u:=l-x) (v:=x-r) (c:=0.34) hq (by linarith) le_rfl
    intro i _
    rw [show l-x-((i.val:ℝ)/80-x) = l-(i.val:ℝ)/80 by ring,
      show x-r+((i.val:ℝ)/80-x) = (i.val:ℝ)/80-r by ring]
    exact hn i

variable [DecidableEq I] {node : B.Outcome → Node → ℤ}

theorem NodeEnvelope.support (h : B.NodeEnvelope a b node) {x y : ℝ}
    (hx : x ∈ Set.Icc (-20:ℝ) 20)
    (hd : ∃ F : B.Outcome → ℝ → ℝ, (∀ o, B.DrawTerm a b o (F o)) ∧
      Support B.law (1/20) y (fun o => F o x)) :
    ∃ (draw : B.Outcome → ℝ) (q : Law Node),
      Support B.law (1/20) y draw ∧ q.w = (fun i => tent i x) ∧
      ∀ o, Support q (1/80) (draw o) (fun i => (node o i : ℝ) / S) := by
  obtain ⟨F, hF, hy⟩ := hd
  obtain ⟨q, hq, hc⟩ := hat_law hx
  exact ⟨fun o => F o x, q, hy, hq, fun o => (hF o).mesh x q hc (node o) (h o _ (hF o))⟩

theorem NodeEnvelope.transfer [Grid.Receipts] (h : B.NodeEnvelope a b node)
    (y : ℝ → ℝ) (hy : Integrable y sourceMeasure)
    (hd : ∀ x ∈ Set.Icc (-20:ℝ) 20, ∃ F : B.Outcome → ℝ → ℝ,
      (∀ o, B.DrawTerm a b o (F o)) ∧ Support B.law (1/20) (y x) (fun o => F o x))
    (hfloor : ∀ o i, -20000000 ≤ node o i) :
    B.law.avg (fun o => net ((∑ i, nodeMass inputs i * node o i) + B.extra inputs o)) ≤
      (∫ x, y x ∂sourceMeasure) + B.trueCredit inputs :=
  B.actual_transfer y node hy (fun x hx => h.support hx (hd x hx)) hfloor

end AppendixC.Source.Book
