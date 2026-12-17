import CActual
import Witsenhausen.Bellman.Pruning

/-! Proposition C.1, the literal expectation inequality, and the last
paragraph of Appendix C using the two sweeps of Algorithm 1. -/
noncomputable section
open AppendixC.Source MeasureTheory
namespace GridTransfer
variable {Ω I E N V : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype N]
  [Fintype E] {η ν a h q : ℝ} {B : Book Ω I E η ν}

def rawCost (B : Book Ω I E η ν) (mass : N → ℝ) (f : Ω × (I → Bool) → N → ℝ)
    (o : Ω × (I → Bool)) := (∑ i, mass i * f o i) + B.cost o

theorem expected_raw (a h q : ℝ) (mass : N → ℝ) (f : Ω × (I → Bool) → N → ℝ) :
    B.law.avg (adjusted B a h q mass f) =
    B.law.avg (rawCost B mass f) - (q*(1-∑ i, mass i)+a*(η^2+h^2)/4) :=
  avg_shift B.law (rawCost B mass f) (margin a η h q (∑ i, mass i))

variable (P : Path B a)
theorem rounding_margin (G : Measure ℝ) [IsFiniteMeasure G] (hG : G.real Set.univ ≤ 1)
    (ha : 0 ≤ a) (hη : 0 < η) (hν : 0 ≤ ν) (hq : 0 ≤ q)
    (nodes mass : N → ℝ) (hat : N → ℝ → ℝ) (f : Ω × (I → Bool) → N → ℝ)
    (Y H : ℝ → ℝ) (hy : Integrable Y G)
    (hhat : ∀ i, Integrable (hat i) G)
    (hmass : ∀ i, 0 ≤ mass i ∧ mass i ≤ ∫ x, hat i x ∂G)
    (hfloor : ∀ u i, -q ≤ f u i)
    (hn : ∀ u i, P.Tests u (nodes i) (f u i) (Incident (P.Z u.1) (nodes i)))
    (hx : ∀ᵐ x ∂G, P.Active x (Y x) ∧ Nonempty (P.Mesh nodes x h (fun i => hat i x)))
    (bridge : (∫ x, Y x ∂G) + B.exactCost ≤ ∫ x, H x ∂G) :
    B.law.avg (rawCost B mass f) - (q*(1-∑ i, mass i)+a*(η^2+h^2)/4) ≤ ∫ x, H x ∂G := by
  rw [← expected_raw]
  exact grid_transfer P G hG ha hη hν hq nodes mass hat f Y H hy hhat hmass hfloor hn hx bridge

namespace BellmanLink
open Bellman
variable {g : Graph V} [DecidableEq V] (p : g.Plan) (idx : V → ℤ)

/-- Only realized spacing classes will be queried. -/
def scores (k : ℤ) : Set ℝ :=
  {s | ∃ u v, g.link u v ∧ idx v - idx u = k ∧ p.score u v = s}

def table (δ : ℝ) (k : ℤ) : ℝ := sInf (scores p idx k) - δ

theorem scores_finite (k : ℤ) : (scores p idx k).Finite := by
  have : Finite V := List.finite_toSet p.increasing.vertices |>.to_subtype
    |>.of_surjective (fun v => v.val) (fun v => ⟨⟨v, p.increasing.covers v⟩,rfl⟩)
  refine (Set.finite_range (fun e : V × V => p.score e.1 e.2)).subset ?_
  rintro _ ⟨u,v,_,_,rfl⟩
  exact ⟨(u,v),rfl⟩

theorem table_le (δ : ℝ) {u v : V} (he : g.link u v) :
    table p idx δ (idx v - idx u) ≤ p.score u v - δ :=
  sub_le_sub_right (csInf_le (scores_finite p idx _).bddBelow ⟨u,v,he,rfl,rfl⟩) _

/-- A path realizing the draw and its selected consecutive pair.
The raw graph cost may be rounded down further. -/
def Realizes (g : Graph V) (idx : V → ℤ) (k : ℤ) (price : ℝ) : Prop :=
  ∃ (x : V) (xs : List V) (u v : V), (x :: xs).IsChain g.link ∧
    List.IsInfix [u,v] (x :: xs) ∧ idx v - idx u = k ∧ g.cost x xs ≤ price

theorem draw_bound {F : ℤ → ℝ} {δ price : ℝ} {k : ℤ}
    (ht : ∀ u v, g.link u v → F (idx v - idx u) ≤ p.score u v - δ)
    (hr : Realizes g idx k price) : F k ≤ price - δ := by
  obtain ⟨x,xs,u,v,hc,hi,rfl,hcost⟩ := hr
  have he := (List.isChain_cons_cons.mp (hc.infix hi)).1
  have hm : p.score u v ≤ g.cost x xs := (p.edge_min he).2 ⟨x,xs,hc,hi,rfl⟩
  exact (ht u v he).trans (sub_le_sub_right (hm.trans hcost) _)

theorem spacing_from_sweeps (e : E) (hη : 0 < η) (grid : Ω → I → ℤ)
    (hz : ∀ o i, P.Z o i = η*(grid o i:ℝ))
    (mass : N → ℝ) (f : Ω × (I → Bool) → N → ℝ)
    (realize : ∀ o, Realizes g idx (grid o.1 (B.stop e) - grid o.1 (B.start e))
      (rawCost B mass f o))
    {H : ℝ} (upper : B.law.avg (adjusted B a h q mass f) ≤ H) :
    let r := (P.z (B.stop e)-P.z (B.start e))/η
    let F := table p idx (margin a η h q (∑ i, mass i))
    ∃ k : ℤ, (k:ℝ) ≤ r ∧ r ≤ (k:ℝ)+1 ∧ (1-(r-k))*F k+(r-k)*F (k+1) ≤ H := by
  apply P.spacing_bound e hη grid hz _ (adjusted B a h q mass f) _ upper
  exact fun o => draw_bound p idx (fun _ _ he => table_le p idx _ he) (realize o)
end BellmanLink
end GridTransfer
