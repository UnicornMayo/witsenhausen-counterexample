import Witsenhausen.Bellman.Sweep

/-! The finite dynamic program. For an ordered directed acyclic graph every
conditional infimum is attained. The argument permits negative site and
edge costs. No bounds on individual costs are needed. -/
noncomputable section
namespace Bellman.Graph
variable {V : Type*} (g : Graph V)

def forwardCosts : Sweep.Costs V :=
  ⟨fun v => g.left v + g.node v, fun u v => g.edge u v + g.node v⟩

def backwardCosts : Sweep.Costs V :=
  ⟨fun u => g.right u + g.node u, fun v u => g.node u + g.edge u v⟩

theorem prefixes : Sweep.Decomposes g.link g.forwardCosts g.fwdCosts := by
  intro v x
  constructor
  · rintro ⟨a,xs,h,rfl,rfl⟩
    induction xs using List.reverseRecOn with
    | nil => exact Or.inl rfl
    | append_singleton ys y _ =>
      obtain ⟨hy,he,_⟩ := (g.chain_append a ys y []).mp h
      rw [endSite_append,endSite]
      refine Or.inr ⟨endSite a ys,he,_,⟨a,ys,hy,rfl,rfl⟩,?_⟩
      rw [body_append,body]
      simp only [forwardCosts,add_assoc]
  · rintro (rfl|⟨u,huv,_,⟨a,xs,h,rfl,rfl⟩,rfl⟩)
    · exact ⟨v,[],List.IsChain.singleton _,rfl,rfl⟩
    · refine ⟨a,xs ++ [v],(g.chain_append a xs v []).mpr
        ⟨h,huv,List.IsChain.singleton _⟩,endSite_append a xs v [],?_⟩
      rw [body_append,body]
      simp only [forwardCosts,add_assoc]

theorem suffixes :
    Sweep.Decomposes (fun v u => g.link u v) g.backwardCosts g.backCosts := by
  intro u x
  constructor
  · rintro ⟨ys,h,rfl⟩
    cases ys with
    | nil => exact Or.inl (add_comm _ _)
    | cons v vs =>
      obtain ⟨he,hv⟩ := List.isChain_cons_cons.mp h
      refine Or.inr ⟨v,he,_,⟨vs,hv,rfl⟩,?_⟩
      rw [body,endSite]
      unfold backwardCosts
      dsimp only
      ring
  · rintro (rfl|⟨v,huv,_,⟨vs,h,rfl⟩,rfl⟩)
    · exact ⟨[],List.IsChain.singleton _,add_comm _ _⟩
    · refine ⟨v::vs,List.IsChain.cons_cons huv h,?_⟩
      rw [body,endSite]
      unfold backwardCosts
      dsimp only
      ring

/-- An algorithm input has both adjacency lists. In particular neither
sweep has to search the graph to find the neighbors. -/
structure Plan where
  increasing : Sweep.Order g.link
  decreasing : Sweep.Order (fun v u => g.link u v)
  reversed : decreasing.vertices = increasing.vertices.reverse

namespace Plan
variable {g : Graph V}

/-- Construct one plan by sorting the sites by position. Ties between
unlinked vertices may be resolved in either order. -/
def ofPositions [Fintype V] (z : V → ℝ)
    (step : ∀ u v, g.link u v → z u < z v) : g.Plan := by
  classical
  let le := fun u v => decide (z u ≤ z v)
  let l := (Finset.univ : Finset V).toList.mergeSort le
  have hall (v : V) : v ∈ l := by simp [l]
  have hn : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have hs : l.Pairwise (fun u v => ¬g.link v u) := by
    have hp : l.Pairwise (fun a b => le a b = true) :=
      List.pairwise_mergeSort (le:=le)
        (by simp only [le,decide_eq_true_eq]; exact fun _ _ _ => le_trans)
        (by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _) _
    exact hp.imp fun {u v} h he => (not_lt_of_ge (of_decide_eq_true h)) (step v u he)
  have loop (v : V) : ¬g.link v v := fun h => lt_irrefl _ (step _ _ h)
  exact ⟨⟨l,hall,hn,hs,loop,fun v => l.filter (fun u => decide (g.link u v)),
      fun u v => by simp [hall],fun _ => hn.filter _⟩,
    ⟨l.reverse,fun v => List.mem_reverse.mpr (hall v),by simpa using hn,
      List.pairwise_reverse.mpr hs,loop,fun u => l.filter (fun v => decide (g.link u v)),
      fun v u => by simp [hall],fun _ => hn.filter _⟩,rfl⟩

theorem exists_of_bounds [Fintype V] (hb : g.Bounds) : Nonempty g.Plan := by
  obtain ⟨z,_,_,_,_,hd,_,_,he,_⟩ := hb
  exact ⟨ofPositions z fun u v h => lt_of_lt_of_le (lt_add_of_pos_right _ hd) (he u v h)⟩

variable [DecidableEq V] (p : g.Plan)

/-- The forward and backward tables are computed by one fold each. -/
def forward : V → ℝ := Sweep.run p.increasing g.forwardCosts p.increasing.vertices 0
def backward : V → ℝ := Sweep.run p.decreasing g.backwardCosts p.decreasing.vertices 0

theorem forward_min (v : V) : IsLeast (g.fwdCosts v) (p.forward v) :=
  Sweep.correct p.increasing g.prefixes 0 v

theorem backward_min (v : V) : IsLeast (g.backCosts v) (p.backward v) :=
  Sweep.correct p.decreasing g.suffixes 0 v

theorem forward_eq : p.forward = g.fwd :=
  funext fun v => (p.forward_min v).csInf_eq.symm

theorem backward_eq : p.backward = g.back :=
  funext fun v => (p.backward_min v).csInf_eq.symm

/-- Every vertex is processed once in each order. A given edge appears
once in the incoming list of its head and once in the outgoing list of its tail. -/
theorem visits {u v : V} (he : g.link u v) :
    p.increasing.vertices.count v = 1 ∧ p.decreasing.vertices.count u = 1 ∧
    (p.increasing.pred v).count u = 1 ∧ (p.decreasing.pred u).count v = 1 := by
  classical
  have h₁ := Sweep.visits p.increasing u v
  have h₂ := Sweep.visits p.decreasing v u
  exact ⟨h₁.1,h₂.1,by simpa [he] using h₁.2,by simpa [he] using h₂.2⟩

end Plan
end Bellman.Graph
