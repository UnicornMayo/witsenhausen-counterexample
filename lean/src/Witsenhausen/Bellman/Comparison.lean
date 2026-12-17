import Witsenhausen.Bellman.Sites

/-!
# The selected path inequality (4.11)

A pointwise estimate is integrated on each interval. The common estimator
then bounds the *sum* of the binary costs. No distribution on paths, grid
of sites, or assumption that the state measure is atomless is needed.
-/

open MeasureTheory Set
namespace Bellman.Sites
variable {V : Type*} {μ : Measure ℝ} {D : Sites V μ} {g : ℝ → ℝ}
  {u v : V} {us : List V}

section Integrated
variable [IsFiniteMeasure μ]

theorem LeftTest.integral (ht : D.LeftTest g v) (hg : D.Estimates g)
    (hi : Integrable (D.H g) μ) :
    D.left v ≤ ∫ x in Iio (D.z v), D.H g x ∂μ := by
  apply integral_mono_ae (leftBound_integrable D.r (D.z v) (D.R v) (D.localCost v)).restrict
    hi.restrict
  apply (ae_restrict_iff' measurableSet_Iio).mpr
  filter_upwards [ht] with x h
  intro hx
  apply leftBound_le
  intro hcap hv
  obtain ⟨s, hsv, ⟨heq, hc⟩, hp⟩ := h hx hcap hv
  exact ⟨s, D.e g s, projectedRisk g (D.law s) s (D.z v), hsv, heq, hc,
    projectedRisk_nonneg (hg s) _, projectedRisk_le (hg s) _, hp⟩

theorem RightTest.integral (ht : D.RightTest g u) (hg : D.Estimates g)
    (hi : Integrable (D.H g) μ) :
    D.right u ≤ ∫ x in Ici (D.z u), D.H g x ∂μ := by
  apply integral_mono_ae (rightBound_integrable D.r (D.z u) (D.R u) (D.localCost u)).restrict
    hi.restrict
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  filter_upwards [ht] with x h
  intro hx
  apply rightBound_le
  intro hcap hu
  obtain ⟨s, hus, ⟨heq, hc⟩, hp⟩ := h hx hcap hu
  exact ⟨s, D.e g s, projectedRisk g (D.law s) s (D.z u), hus, heq, hc,
    projectedRisk_nonneg (hg s) _, projectedRisk_le (hg s) _, hp⟩

theorem GapTest.integral (ht : D.GapTest g u v) (hg : D.Estimates g)
    (hi : Integrable (D.H g) μ) :
    D.gap u v ≤ ∫ x in Ico (D.z u) (D.z v), D.H g x ∂μ := by
  apply integral_mono_ae (gapBound_integrable D.r (D.z u) (D.z v) (D.R u) (D.R v)
    (D.localCost u) (D.localCost v)).restrict hi.restrict
  apply (ae_restrict_iff' measurableSet_Ico).mpr
  filter_upwards [ht] with x h
  intro hx
  apply gapBound_le
  intro hcap hu hv
  obtain ⟨s, hus, hsv, ⟨heq, hc⟩, hl, hr⟩ := h hx hcap hu hv
  exact ⟨s, D.e g s, projectedRisk g (D.law s) s (D.z u),
    projectedRisk g (D.law s) s (D.z v), hus, hsv, heq, hc,
    projectedRisk_nonneg (hg s) _, projectedRisk_nonneg (hg s) _,
    projectedRisk_add_le (hg s) hus hsv, hl, hr⟩

/-- Every state not strictly to the left of the head is charged once.
This induction includes an atom at the last site in the right exterior. -/
theorem tail_bound (hg : D.Estimates g) (hi : Integrable (D.H g) μ)
    (path : (u :: us).IsChain D.link) (test : (u :: us).IsChain (D.GapTest g))
    (last : D.RightTest g (endSite u us)) :
    links D.gap u us + D.right (endSite u us) ≤ ∫ x in Ici (D.z u), D.H g x ∂μ := by
  induction us generalizing u with
  | nil =>
    rw [links, zero_add, endSite]
    exact RightTest.integral last hg hi
  | cons v vs ih =>
    have huv := D.forward _ _ path.rel
    have hd : Disjoint (Ico (D.z u) (D.z v)) (Ici (D.z v)) :=
      disjoint_left.mpr fun _ h h' => (not_le.mpr h.2) h'
    rw [links, endSite, add_assoc, ← Ico_union_Ici_eq_Ici huv,
      setIntegral_union hd measurableSet_Ici hi.integrableOn hi.integrableOn]
    exact add_le_add (test.rel.integral hg hi) (ih path.tail test.tail last)

theorem Selected.integrated (sel : D.Selected g u us) (hg : D.Estimates g)
    (hi : Integrable (D.H g) μ) : D.uncorrected u us ≤ ∫ x, D.H g x ∂μ := by
  have hd : Disjoint (Iio (D.z u)) (Ici (D.z u)) :=
    disjoint_left.mpr fun x h h' => (not_le.mpr (show x < D.z u from h)) h'
  rw [uncorrected, add_assoc, ← setIntegral_univ, ← Iio_union_Ici (a := D.z u),
    setIntegral_union hd measurableSet_Ici hi.integrableOn hi.integrableOn]
  exact add_le_add (sel.first.integral hg hi) (tail_bound hg hi sel.path sel.inner sel.last)

/-- With no incident sites the terminal rule uses c times the actual mass. -/
theorem EmptyTest.integrated (ht : D.EmptyTest g) (hi : Integrable (D.H g) μ) :
    D.r.c * μ.real univ ≤ ∫ x, D.H g x ∂μ := by
  rw [mul_comm, ← smul_eq_mul, ← integral_const]
  apply integral_mono_ae (integrable_const _) hi
  filter_upwards [ht] with x hx
  apply emptyBound_le (x := x)
  intro hcap
  obtain ⟨s, heq, hc⟩ := hx hcap
  exact ⟨s, D.e g s, heq, hc⟩

end Integrated

/-- Reserve the left debit at the head for a possible predecessor. The
remaining allowance pays all edges exactly once even at interior sites. -/
theorem pair_sum_with_head (hg : D.Estimates g) (path : (u :: us).IsChain D.link)
    (acc : ∀ v ∈ u :: us, D.Within g v) :
    leftDebit g (D.ℓ u) (D.z u) (D.w u) + links D.pair u us ≤
      ((u :: us).map D.budget).sum := by
  induction us generalizing u with
  | nil =>
    have cap := debits_le (hg.masked u) (D.weight u) (acc u List.mem_cons_self)
    have hr := rightDebit_nonneg (hg.masked u) (D.weight u)
    simp only [links, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, budget]
    linarith only [hr, cap]
  | cons v vs ih =>
    have cap := debits_le (hg.masked u) (D.weight u) (acc u List.mem_cons_self)
    have hp := binaryPrice_le (hg.masked u) (hg.masked v)
      (D.forward _ _ path.rel) (D.weight u) (D.weight v)
    have rest := ih path.tail (fun w hw => acc w (List.mem_cons_of_mem _ hw))
    rw [links, List.map_cons, List.sum_cons]
    change _ ≤ D.budget u at cap
    change D.pair u v ≤ _ at hp
    linarith only [cap, hp, rest]

theorem Selected.pairs (sel : D.Selected g u us) (hg : D.Estimates g) :
    links D.pair u us ≤ ((u :: us).map D.budget).sum :=
  (le_add_of_nonneg_left (leftDebit_nonneg (hg.masked u) (D.weight u))).trans
    (pair_sum_with_head hg sel.path sel.accurate)

theorem Selected.correction (sel : D.Selected g u us) (hg : D.Estimates g) :
    D.corrected u us ≤ D.uncorrected u us := by
  unfold corrected
  linarith only [sel.pairs hg]

/-- The integrated inequality in Theorem 4.7. -/
theorem bridge [IsFiniteMeasure μ] (sel : D.Selected g u us) (hg : D.Estimates g)
    (hi : Integrable (D.H g) μ) : D.corrected u us ≤ ∫ x, D.H g x ∂μ :=
  (sel.correction hg).trans (sel.integrated hg hi)

theorem body_eq (D : Sites V μ) (u : V) (us : List V) :
    D.graph.body u us = links D.gap u us - ((u :: us).map D.budget).sum + links D.pair u us := by
  induction us generalizing u with
  | nil => simp [Graph.body, links, graph]
  | cons v vs ih =>
    rw [Graph.body, ih, links, links]
    simp only [graph, List.map_cons, List.sum_cons]
    ring

/-- This identity also holds on paths incompatible with every common estimator. -/
theorem cost_eq (D : Sites V μ) (u : V) (us : List V) :
    D.graph.cost u us = D.corrected u us := by
  rw [Graph.cost, body_eq, corrected, uncorrected]
  simp only [graph]
  ring

theorem Selected.cost_le [IsFiniteMeasure μ] (sel : D.Selected g u us) (hg : D.Estimates g)
    (hi : Integrable (D.H g) μ) : D.graph.cost u us ≤ ∫ x, D.H g x ∂μ :=
  (D.cost_eq u us).trans_le (bridge sel hg hi)

end Bellman.Sites
