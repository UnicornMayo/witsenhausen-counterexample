import TiltActual
import TiltPair
import Actual

/-! Connect the signed charge ledger to a complete ordered path. -/
namespace AppendixC.Source
open Grid OrderedPath Finset MeasureTheory

variable {I : Type*} [DecidableEq I]

/-- The finite sets of vertices and edges of a nonempty ordered list. -/
inductive Chain (I : Type*) [DecidableEq I] :
    Finset I → Finset (I × I) → I → I → Prop where
  | first (i : I) : Chain I {i} ∅ i i
  | step {s e a i j} : Chain I s e a i → j ∉ s → (i,j) ∉ e →
      Chain I (insert j s) (insert (i,j) e) a j

theorem Chain.prefix {s : Finset I} {e : Finset (I × I)} {a b : I}
    (h : Chain I s e a b) (g : Model V) (v : I → V)
    (he : ∀ ij ∈ e, g.edge (v ij.1) (v ij.2)) :
    Prefix g (v b) (g.left (v a) + (∑ i ∈ s, g.node (v i)) +
      ∑ ij ∈ e, g.gap (v ij.1) (v ij.2)) := by
  induction h with
  | first i => simpa using Prefix.first (g := g) (v i)
  | @step s e a i j _ hj hnew ih =>
    have hp := ih (fun ij h => he ij (mem_insert_of_mem h))
    have ha : g.edge (v i) (v j) := he (i,j) (mem_insert_self _ _)
    rw [sum_insert hj, sum_insert hnew]
    convert Prefix.step hp ha using 1
    ring

namespace Book
noncomputable section
variable [Fintype I] (B : Book I)

def leftRight (t : Rows) (a b : I) (o : B.Outcome) :=
  right (make t) (mirror (B.vertex o a)) + right (make t) (B.vertex o b)

/-- The node-source component: adding back the charge at each vertex cancels
its negative mark term. The gap-source component excludes the binary credit. -/
def sourceOnly (t : Rows) (a b : I) (o : B.Outcome) :=
  B.leftRight t a b o +
    (∑ i, (fee (make t) (B.vertex o i) + B.bill t i o)) +
    ∑ e ∈ B.edges, gapSource (make t) (B.vertex o e.1) (mirror (B.vertex o e.2))

omit [DecidableEq I] in
theorem gap_decomposition (t : Rows) (o : B.Outcome) :
    (∑ e ∈ B.edges, gap (make t) (B.vertex o e.1) (mirror (B.vertex o e.2))) =
    (∑ e ∈ B.edges, gapSource (make t) (B.vertex o e.1) (mirror (B.vertex o e.2))) +
      ∑ e ∈ B.edges, B.edge t e o := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun e _ => gap_split _ _ _

theorem complete_charge {a b : I} (h : Chain I univ B.edges a b)
    (t : Rows) (o : B.Outcome) :
    CompleteAt (make t) (B.sourceOnly t a b o + B.extra t o - Grid.delta) := by
  have hp := h.prefix (graph (make t)) (B.vertex o) (B.allowed o)
  unfold CompleteAt
  refine Or.inr ⟨B.vertex o b, _, hp, ?_⟩
  simp only [graph, sourceOnly, extra, leftRight, sum_add_distrib, gap_decomposition]
  ring

theorem lower_net [Grid.Receipts] {a b : I} (h : Chain I univ B.edges a b) (o : B.Outcome) :
    0.1665333834297198835 ≤ net (B.sourceOnly inputs a b o + B.extra inputs o) := by
  have h₁ := exact_graph.all.2 _ (B.complete_charge h inputs o)
  have he : Grid.delta = deduction := by decide
  rw [he] at h₁
  have h₂ : (666133533718879534:ℝ) ≤
      ((B.sourceOnly inputs a b o + B.extra inputs o - deduction : ℤ) : ℝ) := by
    exact_mod_cast h₁
  unfold net
  rw [← output_arithmetic.1]
  exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)

/-- The checking of source assumptions is separated from the graph lookup.
The finite inputs come from Grid.Receipts. -/
theorem list_bound [Grid.Receipts] {a b : I} (h : Chain I univ B.edges a b) {X K : Type*}
    [MeasurableSpace X] [Fintype K] (μ : Measure X) [IsFiniteMeasure μ]
    (hat : K → X → ℝ) (y : X → ℝ) (node : B.Outcome → K → ℤ) (mass : K → ℤ)
    (hs : ∀ o, B.sourceOnly inputs a b o = ∑ i, mass i * node o i)
    (hμ : μ.real Set.univ ≤ 1) (hhat : ∀ i, Integrable (hat i) μ) (hy : Integrable y μ)
    (hpoint : ∀ᵐ x ∂μ, ∃ (draw : B.Outcome → ℝ) (q : Law K),
      Support B.law (1/20) (y x) draw ∧ q.w = (fun i => hat i x) ∧
      ∀ o, Support q (1/80) (draw o) (fun i => (node o i : ℝ) / S))
    (hmass : ∀ i, (mass i : ℝ) / S ≤ ∫ x, hat i x ∂μ)
    (hT : ∑ i, mass i = 1999871702)
    (hfloor : ∀ o i, -20000000 ≤ node o i) :
    0.1665333834297198835 ≤ (∫ x, y x ∂μ) + B.trueCredit inputs := by
  have h₁ := B.net_transfer μ hat y node mass hμ hhat hy hpoint hmass hT hfloor
  have h₂ := B.law.mono (f := fun _ => 0.1665333834297198835)
    (g := fun o => net ((∑ i, mass i * node o i) + B.extra inputs o))
    (fun o => by rw [← hs o]; exact B.lower_net h o)
  apply le_trans _ h₁
  simpa only [Law.avg, ← sum_mul, B.law.total, one_mul] using h₂

#print axioms list_bound

end
end Book
end AppendixC.Source

