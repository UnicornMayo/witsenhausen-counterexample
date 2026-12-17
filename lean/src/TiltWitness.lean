import TiltPath

/-! Every endpoint and every edge in the same ordered draw is a witness
at the full path cost. -/
namespace AppendixC.Source
open OrderedPath Grid Finset

variable {I : Type*} [DecidableEq I]

theorem Chain.witness {s : Finset I} {e : Finset (I × I)} {a b : I}
    (h : Chain I s e a b) (g : Model V) (v : I → V)
    (he : ∀ ij ∈ e, g.edge (v ij.1) (v ij.2)) {r : ℤ} (hr : Suffix g (v b) r) :
    let c := g.left (v a) + (∑ i ∈ s, g.node (v i)) +
      (∑ ij ∈ e, g.gap (v ij.1) (v ij.2)) + r - g.node (v b)
    Through g (.start (v a)) c ∧ ∀ ij ∈ e, Through g (.crossing (v ij.1) (v ij.2)) c := by
  induction h generalizing r with
  | first i =>
    refine ⟨⟨r,hr,?_⟩, fun ij hh => (notMem_empty _ hh).elim⟩
    simp
    ring
  | @step s e a i j h hj hnew ih =>
    have ht : ∀ ij ∈ e, g.edge (v ij.1) (v ij.2) := fun ij h => he ij (mem_insert_of_mem h)
    have ha : g.edge (v i) (v j) := he (i,j) (mem_insert_self _ _)
    have hh := ih ht (Suffix.step ha hr)
    let P := g.left (v a) + (∑ i ∈ s, g.node (v i)) + ∑ ij ∈ e, g.gap (v ij.1) (v ij.2)
    change Through g (.start (v a)) (P + _ - _) ∧ _ at hh
    dsimp only
    rw [sum_insert hj, sum_insert hnew]
    have hcost :
        g.left (v a) + (g.node (v j) + ∑ k ∈ s, g.node (v k)) +
          (g.gap (v i) (v j) + ∑ ij ∈ e, g.gap (v ij.1) (v ij.2)) + r - g.node (v j) =
          P + (g.node (v i) + g.gap (v i) (v j) + r) - g.node (v i) := by
      unfold P
      ring
    dsimp only
    rw [hcost]
    refine ⟨hh.1, ?_⟩
    intro ij hij
    rcases mem_insert.mp hij with rfl|hij
    · refine ⟨ha, P, r, h.prefix g v ht, hr, ?_⟩
      dsimp only
      ring
    · exact hh.2 ij hij

namespace Book
variable [Fintype I] (B : Book I)

/-- The start, finish and edge witnesses at the actual signed path cost.
Right endpoints are reflected for Grid.Cross. -/
theorem witnesses {a b : I} (h : Chain I univ B.edges a b) (t : Rows) (o : B.Outcome) :
    let c := B.sourceOnly t a b o + B.extra t o - Grid.delta
    Through (graph (make t)) (.start (B.vertex o a)) (c + Grid.delta) ∧
    Through (graph (make t)) (.finish (B.vertex o b)) (c + Grid.delta) ∧
    ∀ ij ∈ B.edges, Cross (make t) (B.vertex o ij.1) (mirror (B.vertex o ij.2)) c := by
  let g := graph (make t)
  let v := B.vertex o
  let P := g.left (v a) + (∑ i, g.node (v i)) +
    (∑ ij ∈ B.edges, g.gap (v ij.1) (v ij.2))
  let c := B.sourceOnly t a b o + B.extra t o - Grid.delta
  have hc : c + Grid.delta = P + g.right (v b) := by
    simp only [c, P, g, v, graph, sourceOnly, extra, leftRight, sum_add_distrib, gap_decomposition]
    ring
  have h₁ := h.witness g v (B.allowed o) (Suffix.last (v b))
  change Through g (.start (v a)) (P + _ - _) ∧
    ∀ ij ∈ B.edges, Through g (.crossing (v ij.1) (v ij.2)) (P + _ - _) at h₁
  rw [show P + (g.node (v b) + g.right (v b)) - g.node (v b) = c + Grid.delta by
    rw [hc]; ring] at h₁
  refine ⟨h₁.1, ⟨P, h.prefix g v (B.allowed o), hc⟩, ?_⟩
  intro ij hij
  unfold Cross
  rw [mirror_inv]
  exact h₁.2 ij hij

end Book
end AppendixC.Source

