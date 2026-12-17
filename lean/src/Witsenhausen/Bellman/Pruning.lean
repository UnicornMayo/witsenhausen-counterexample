import Witsenhausen.Bellman.Finite

/-! Exact pruning in Algorithm 1. A surviving edge has a genuine path
witness, including when the minimum cost equals the test threshold. -/
noncomputable section
namespace Bellman.Graph.Plan
variable {V : Type*} [DecidableEq V] {g : Graph V} (p : g.Plan)

/-- Pairwise test after the two sweeps. -/
def score (u v : V) := p.forward u + g.edge u v + p.backward v

theorem edge_min {u v : V} (he : g.link u v) :
    IsLeast (g.edgeCosts u v) (p.score u v) := by
  have f := p.forward_min u
  have b := p.backward_min v
  refine ⟨(g.mem_edgeCosts he).mpr ⟨_,f.1,_,b.1,rfl⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := (g.mem_edgeCosts he).mp hx
  exact add_le_add (add_le_add_left (f.2 hy) _) (b.2 hz)

theorem first_min (u : V) :
    IsLeast (g.startCosts u) (g.left u + p.backward u) := by
  have h := p.backward_min u
  obtain ⟨us,hc,he⟩ := h.1
  constructor
  · exact ⟨us,hc,by rw [he,cost,add_assoc]⟩
  · rintro _ ⟨xs,hx,rfl⟩
    rw [cost,add_assoc]
    exact add_le_add_right (h.2 ⟨xs,hx,rfl⟩) _

theorem last_min (v : V) :
    IsLeast (g.endCosts v) (p.forward v + g.right v) := by
  have h := p.forward_min v
  obtain ⟨u,us,hc,hv,he⟩ := h.1
  constructor
  · exact ⟨u,us,hc,hv,by rw [he,cost,hv]⟩
  · rintro _ ⟨x,xs,hx,rfl,rfl⟩
    exact add_le_add_left (h.2 ⟨x,xs,hx,rfl,rfl⟩) _

theorem passes_iff {u v : V} (he : g.link u v) (U : ℝ) :
    p.score u v ≤ U ↔
      ∃ x xs, (x :: xs).IsChain g.link ∧ List.IsInfix [u,v] (x::xs) ∧ g.cost x xs ≤ U := by
  constructor
  · intro h
    obtain ⟨x,xs,hc,hi,hx⟩ := (p.edge_min he).1
    exact ⟨x,xs,hc,hi,hx ▸ h⟩
  · rintro ⟨x,xs,hc,hi,hx⟩
    exact ((p.edge_min he).2 ⟨x,xs,hc,hi,rfl⟩).trans hx

/-- Evaluate the tables outside the edge enumeration. The mathematical
program works over the reals and makes no machine-rounding assumptions. -/
def surviving (U : ℝ) : List (V × V) :=
  let F := p.forward
  let B := p.backward
  p.increasing.vertices.flatMap fun v =>
    ((p.increasing.pred v).filter (fun u => decide (F u + g.edge u v + B v ≤ U))).map
      (fun u => (u,v))

theorem mem_surviving (U : ℝ) (u v : V) :
    (u,v) ∈ p.surviving U ↔ g.link u v ∧ p.score u v ≤ U := by
  simp only [surviving,List.mem_flatMap,List.mem_map,List.mem_filter,
    Prod.mk.injEq,decide_eq_true_eq,p.increasing.exactly]
  constructor
  · rintro ⟨w,_,a,⟨he,hs⟩,rfl,rfl⟩
    exact ⟨he,hs⟩
  · rintro ⟨he,hs⟩
    exact ⟨v,p.increasing.covers _,u,⟨he,hs⟩,rfl,rfl⟩

theorem exact_edges (U : ℝ) (u v : V) :
    (u,v) ∈ p.surviving U ↔
      ∃ x xs, (x :: xs).IsChain g.link ∧ List.IsInfix [u,v] (x::xs) ∧ g.cost x xs ≤ U := by
  rw [p.mem_surviving]
  constructor
  · rintro ⟨he,hs⟩
    exact (p.passes_iff he U).mp hs
  · intro h
    obtain ⟨x,xs,hc,hi,hx⟩ := h
    have he := (List.isChain_cons_cons.mp (hc.infix hi)).1
    exact ⟨he,(p.passes_iff he U).mpr ⟨x,xs,hc,hi,hx⟩⟩

/-- Each surviving edge has a witness built entirely from surviving edges. -/
theorem witness {u v : V} {U : ℝ} (h : (u,v) ∈ p.surviving U) :
    ∃ x xs, (x :: xs).IsChain g.link ∧ List.IsInfix [u,v] (x::xs) ∧ g.cost x xs ≤ U ∧
      ∀ a b, List.IsInfix [a,b] (x::xs) → (a,b) ∈ p.surviving U := by
  obtain ⟨x,xs,hc,hi,hu⟩ := (p.exact_edges U u v).mp h
  exact ⟨x,xs,hc,hi,hu,fun a b hab => (p.exact_edges U a b).mpr ⟨x,xs,hc,hab,hu⟩⟩

end Bellman.Graph.Plan
