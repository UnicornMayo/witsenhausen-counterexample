import Witsenhausen.Bellman.Comparison

/-!
# Continuous Bellman comparison, Theorem 4.8

The two layers are independent. The selected path comparison is valid
without bounded graph costs. The dynamic program minimizes over *all*
admissible paths without any assumptions about a common estimator on them.
-/

open MeasureTheory Set
noncomputable section
namespace Bellman
variable {V : Type*}

namespace Graph
variable {G : Graph V} {u v : V}

/-- The two greatest subsolutions and all three constrained infima, (4.12).
The equality signs here are equalities of values, not existence of minimizers. -/
structure Optimality (G : Graph V) : Prop where
  forward : IsGreatest {f | G.FwdSub f} G.fwd
  backward : IsGreatest {f | G.BackSub f} G.back
  edge : ∀ u v, G.link u v →
    sInf (G.edgeCosts u v) = G.fwd u + G.edge u v + G.back v
  first : ∀ u, sInf (G.startCosts u) = G.left u + G.back u
  last : ∀ v, sInf (G.endCosts v) = G.fwd v + G.right v

theorem optimality (hb : G.Bounds) : G.Optimality :=
  ⟨G.fwd_greatest hb, G.back_greatest hb, fun _ _ => G.edge_inf hb,
    G.start_inf hb, G.end_inf hb⟩

/-- An arbitrary pair of subsolutions can certify a constrained lower bound.
Only the best such certificate needs the existence hypotheses on the graph. -/
theorem edge_certificate {f b : V → ℝ} (hf : G.FwdSub f) (hb : G.BackSub b)
    (huv : G.link u v) : f u + G.edge u v + b v ∈ lowerBounds (G.edgeCosts u v) := by
  intro c hc
  obtain ⟨_, ⟨x, xs, hp, rfl, rfl⟩, _, ⟨ys, hs, rfl⟩, rfl⟩ :=
    (G.mem_edgeCosts huv).mp hc
  exact add_le_add (add_le_add_left (hf.on_path hp) _) (hb.on_path hs)

/-- Sharpness for a fixed consecutive pair. Any lower bound valid on
the full family is proved by two compatible Bellman inequalities. -/
theorem edge_lower_iff (hb : G.Bounds) (huv : G.link u v) (M : ℝ) :
    M ∈ lowerBounds (G.edgeCosts u v) ↔
      ∃ f b, G.FwdSub f ∧ G.BackSub b ∧ M ≤ f u + G.edge u v + b v := by
  constructor
  · intro h
    exact ⟨G.fwd, G.back, G.fwd_sub hb, G.back_sub hb, (G.edge_glb hb huv).2 h⟩
  · rintro ⟨f, b, hf, hc, hm⟩ c h
    exact hm.trans (edge_certificate hf hc huv h)

/-- Equivalence of a global lower bound on nonempty paths and a
backward Bellman certificate. This permits a direct proof by local inequalities. -/
theorem all_paths_iff (hb : G.Bounds) (M : ℝ) :
    (∀ x xs, (x :: xs).IsChain G.link → M ≤ G.cost x xs) ↔
      ∃ b, G.BackSub b ∧ ∀ x, M ≤ G.left x + b x := by
  constructor
  · intro h
    refine ⟨G.back, G.back_sub hb, fun x => (G.start_glb hb x).2 ?_⟩
    rintro _ ⟨xs, hx, rfl⟩
    exact h x xs hx
  · rintro ⟨b, hb', h⟩ x xs hp
    rw [cost, add_assoc]
    exact (h x).trans (add_le_add_right (hb'.on_path hp) _)

end Graph

namespace Sites
variable {μ : Measure ℝ} {D : Sites V μ} {g : ℝ → ℝ} {x u v : V} {xs : List V}

/-- Distinguish the case of no incident sites from a singleton with two
exteriors. A singleton is subject to both exterior tests. -/
def Admitted (D : Sites V μ) (g : ℝ → ℝ) : List V → Prop
  | [] => D.EmptyTest g
  | u :: us => D.Selected g u us

def comparisonCost (D : Sites V μ) : List V → ℝ
  | [] => D.r.c * μ.real univ
  | u :: us => D.corrected u us

/-- A direct way to discharge the graph conditions with the given
site coordinates. Only lower bounds on costs are used. -/
theorem graph_bounds {a b δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hz : ∀ u, a ≤ D.z u ∧ D.z u ≤ b)
    (hs : ∀ u v, D.link u v → D.z u + δ ≤ D.z v)
    (hn : ∀ u, D.w u * D.ξ u ≤ K)
    (he : ∀ u v, D.link u v → -K ≤ D.gap u v + D.pair u v)
    (hl : ∀ u, -K ≤ D.left u) (hr : ∀ u, -K ≤ D.right u) : D.graph.Bounds :=
  ⟨D.z, a, b, δ, K, hδ, hK, hz, hs, fun u => neg_le_neg (hn u), he, hl, hr⟩

variable [IsFiniteMeasure μ]

theorem Admitted.comparison {l : List V} (sel : D.Admitted g l)
    (hg : D.Estimates g) (hi : Integrable (D.H g) μ) :
    D.comparisonCost l ≤ ∫ t, D.H g t ∂μ := by
  cases l with
  | nil => exact EmptyTest.integrated sel hi
  | cons u us => exact bridge (u := u) (us := us) sel hg hi

/-- A lower bound on the integral follows from the empty-list cost,
the two backward Bellman inequalities and one initial inequality. -/
theorem certified_lower {l : List V} (sel : D.Admitted g l)
    (hg : D.Estimates g) (hi : Integrable (D.H g) μ) {M : ℝ} {b : V → ℝ}
    (h0 : M ≤ D.r.c * μ.real univ) (hb : D.graph.BackSub b)
    (hstart : ∀ u, M ≤ D.left u + b u) : M ≤ ∫ t, D.H g t ∂μ := by
  apply le_trans _ (sel.comparison hg hi)
  cases l with
  | nil => exact h0
  | cons u us =>
    change D.Selected g u us at sel
    rw [comparisonCost, ← cost_eq, Graph.cost, add_assoc]
    exact (hstart u).trans (add_le_add_right (hb.on_path sel.path) _)

/-- The three tests used for pruning possible first, last and consecutive
sites of the selected path. Here J may be any upper bound on the restricted
stage cost, for instance the cost of a feasible policy at a minimizer. -/
theorem Selected.tests (sel : D.Selected g x xs) (hg : D.Estimates g)
    (hi : Integrable (D.H g) μ) (hb : D.graph.Bounds) {J : ℝ}
    (hJ : (∫ t, D.H g t ∂μ) ≤ J) :
    D.graph.left x + D.graph.back x ≤ J ∧
    D.graph.fwd (endSite x xs) + D.graph.right (endSite x xs) ≤ J ∧
    ∀ u v, List.IsInfix [u,v] (x :: xs) →
      D.graph.fwd u + D.graph.edge u v + D.graph.back v ≤ J := by
  have h := (sel.cost_le hg hi).trans hJ
  exact ⟨(D.graph.start_le_cost hb sel.path).trans h,
    (D.graph.end_le_cost hb sel.path).trans h,
    fun _ _ huv => (D.graph.edge_le_cost hb sel.path huv).trans h⟩

theorem Selected.exclude_edge (sel : D.Selected g x xs) (hg : D.Estimates g)
    (hi : Integrable (D.H g) μ) (hb : D.graph.Bounds) {J : ℝ}
    (hJ : (∫ t, D.H g t ∂μ) ≤ J) (hm : J < D.graph.fwd u + D.graph.edge u v + D.graph.back v) :
    ¬ List.IsInfix [u,v] (x :: xs) :=
  fun h => (not_le.mpr hm) ((sel.tests hg hi hb hJ).2.2 u v h)

end Sites

/-- Theorem 4.8 for general observation densities and a finite state measure
of finite second moment. The measure can be restricted before applying it. -/
theorem continuous_comparison {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Sites V μ}
    {g : ℝ → ℝ} {l : List V} (hg : D.Estimates g)
    (hm : Integrable (fun t : ℝ => t^2) μ) (sel : D.Admitted g l)
    (hb : D.graph.Bounds) :
    D.comparisonCost l ≤ (∫ t, D.H g t ∂μ) ∧ D.graph.Optimality :=
  ⟨sel.comparison hg (hg.integrable hm), Graph.optimality hb⟩

/-- The paper's Gaussian setting. No square-integrability hypotheses for the
estimator and no measurability hypothesis for the infimum have to be added.
Even the state law outside the bounded region may have infinite second moment. -/
theorem gaussian_continuous_comparison {G : Measure ℝ} [IsFiniteMeasure G]
    {I : Set ℝ} {p q : ℝ} {D : Sites V (G.restrict I)}
    {g : ℝ → ℝ} {l : List V} (hI : I ⊆ Icc p q)
    (hnoise : D.law = normalAt) (hg : LinearEstimator g)
    (sel : D.Admitted g l) (hb : D.graph.Bounds) :
    D.comparisonCost l ≤ (∫ t in I, D.H g t ∂G) ∧ D.graph.Optimality := by
  have he := D.gaussian_estimates hg hnoise
  exact ⟨sel.comparison he (stage_integrableOn D.r.a_pos.le he.nonneg hI),
    Graph.optimality hb⟩

end Bellman
