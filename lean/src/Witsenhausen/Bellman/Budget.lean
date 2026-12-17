import Witsenhausen.Bellman.Comparison

/-!
# Remaining risk budgets along a path (optional extension)

This corollary assumes the attained two-target minimum from (4.2).
It does not require a common estimator across the different pairs.
The continuous Bellman comparison itself does not use this assumption.
-/

noncomputable section
open MeasureTheory
namespace Bellman.Sites

variable {V : Type*} {μ : Measure ℝ} (D : Sites V μ)

/-- The input from the two-target problem. Only allowed edges and
nonnegative initial budgets are used. -/
def PairMinimum (T : V → V → ℝ → ℝ) : Prop :=
  ∀ u v, D.link u v → ∀ r, 0 ≤ r →
    IsLeast {t | ∃ f, RiskOK f (D.ℓ u) (D.z u) ∧ RiskOK f (D.ℓ v) (D.z v) ∧
      risk f (D.ℓ u) (D.z u) ≤ r ∧ risk f (D.ℓ v) (D.z v) = t} (T u v r)

/-- One estimator for each successive pair. At the shared site v the next
estimator can spend at most the allowance left by the previous one.
At the last site the incoming charge alone must fit. -/
def Separate (u : V) : List V → ℝ → Prop
  | [], r => 0 ≤ r
  | v :: vs, r =>
    ∃ f, RiskOK f (D.ℓ u) (D.z u) ∧ RiskOK f (D.ℓ v) (D.z v) ∧
      risk f (D.ℓ u) (D.z u) ≤ r ∧ Separate v vs (D.ξ v - risk f (D.ℓ v) (D.z v))

/-- A possible final remainder after respecting every earlier budget.
Here the last allowance can be overdrawn. -/
def Reaches (u : V) : List V → ℝ → ℝ → Prop
  | [], r, t => r = t
  | v :: vs, r, t =>
    ∃ f, RiskOK f (D.ℓ u) (D.z u) ∧ RiskOK f (D.ℓ v) (D.z v) ∧
      risk f (D.ℓ u) (D.z u) ≤ r ∧ Reaches v vs (D.ξ v - risk f (D.ℓ v) (D.z v)) t

/-- Start with r = ξ u. A negative remainder before the last site stops
the recursion. At the last site return the remainder itself, of either sign. -/
def remaining (T : V → V → ℝ → ℝ) (u : V) : List V → ℝ → Option ℝ
  | [], r => some r
  | v :: vs, r => if 0 ≤ r then remaining T v vs (D.ξ v - T u v r) else none

/-- The affine bound L_i(r) on the uncorrected contribution to the right. -/
def L (u : V) (r : ℝ) : ℝ := D.graph.back u + D.w u * (D.ξ u - r)

variable {D} {T : V → V → ℝ → ℝ} {u v : V} {us vs : List V} {r s t : ℝ}

theorem PairMinimum.antitone (h : D.PairMinimum T) (huv : D.link u v)
    (hr : 0 ≤ r) (hrs : r ≤ s) : T u v s ≤ T u v r := by
  obtain ⟨f, hf, hf', hf₁, hf₂⟩ := (h u v huv r hr).1
  exact (h u v huv s (hr.trans hrs)).2 ⟨f, hf, hf', hf₁.trans hrs, hf₂⟩

theorem separate_iff_reaches :
    D.Separate u us r ↔ ∃ t, D.Reaches u us r t ∧ 0 ≤ t := by
  induction us generalizing u r with
  | nil => simp [Separate, Reaches]
  | cons v vs ih =>
    rw [Separate]
    constructor
    · rintro ⟨f, hf, hf', hf₁, htail⟩
      obtain ⟨t, ht, ht'⟩ := ih.mp htail
      exact ⟨t, ⟨f, hf, hf', hf₁, ht⟩, ht'⟩
    · rintro ⟨t, ⟨f, hf, hf', hf₁, htail⟩, ht⟩
      exact ⟨f, hf, hf', hf₁, ih.mpr ⟨t, htail, ht⟩⟩

/-- For a nonempty tail, increasing the budget only relaxes the very first
inequality. With no tail the entire increase remains at the last site. -/
theorem Reaches.enlarge (h : D.Reaches u us r t) (hrs : r ≤ s) :
    ∃ t', D.Reaches u us s t' ∧ t ≤ t' := by
  cases us with
  | nil =>
    change r = t at h
    exact ⟨s, rfl, h ▸ hrs⟩
  | cons v vs =>
    obtain ⟨f, hf, hf', hf₁, htail⟩ := h
    exact ⟨t, ⟨f, hf, hf', hf₁.trans hrs, htail⟩, le_rfl⟩

/-- The greedy first step is attainable and dominates every other first
step. A later estimator depending on that step can still be used. -/
theorem PairMinimum.reaches_best (h : D.PairMinimum T) (path : (u :: us).IsChain D.link)
    (hreach : D.Reaches u us r t) :
    ∃ b, D.remaining T u us r = some b ∧ D.Reaches u us r b ∧ t ≤ b := by
  induction us generalizing u r t with
  | nil =>
    change r = t at hreach
    exact ⟨r, rfl, rfl, hreach.ge⟩
  | cons v vs ih =>
    obtain ⟨f, hf, hf', hf₁, htail⟩ := hreach
    have hr := (risk_nonneg hf).trans hf₁
    have hm := h u v path.rel r hr
    have hmin := hm.2 ⟨f, hf, hf', hf₁, rfl⟩
    obtain ⟨t', ht', htt'⟩ := htail.enlarge (sub_le_sub_left hmin (D.ξ v))
    obtain ⟨b, hb, hreach', hb'⟩ := ih path.tail ht'
    obtain ⟨g, hg, hg', hg₁, hg₂⟩ := hm.1
    refine ⟨b, ?_, ⟨g, hg, hg', hg₁, ?_⟩, htt'.trans hb'⟩
    · rwa [remaining, ite_eq_left hr]
    · rwa [hg₂]

/-- Every returned number is an attained remainder, including a negative
one returned at the last site. -/
theorem PairMinimum.attained (h : D.PairMinimum T) (path : (u :: us).IsChain D.link)
    (hrun : D.remaining T u us r = some t) : D.Reaches u us r t := by
  induction us generalizing u r with
  | nil => exact Option.some.inj hrun
  | cons v vs ih =>
    rw [remaining] at hrun
    split at hrun
    · rename_i hr
      obtain ⟨g, hg, hg', hg₁, hg₂⟩ := (h u v path.rel r hr).1
      exact ⟨g, hg, hg', hg₁, by rw [hg₂]; exact ih path.tail hrun⟩
    · contradiction

theorem PairMinimum.greatest (h : D.PairMinimum T) (path : (u :: us).IsChain D.link)
    (hrun : D.remaining T u us r = some t) :
    IsGreatest {s | D.Reaches u us r s} t := by
  refine ⟨h.attained path hrun, ?_⟩
  intro s hs
  obtain ⟨b, hb, _, hsb⟩ := h.reaches_best path hs
  exact (Option.some.inj (hb.symm.trans hrun)) ▸ hsb

/-- Exact feasibility. The initial allowance for the whole list is ξ u. -/
theorem PairMinimum.separate_iff (h : D.PairMinimum T) (path : (u :: us).IsChain D.link) :
    D.Separate u us r ↔ ∃ t, D.remaining T u us r = some t ∧ 0 ≤ t := by
  rw [separate_iff_reaches]
  constructor
  · rintro ⟨s, hs, hs'⟩
    obtain ⟨b, hb, _, hsb⟩ := h.reaches_best path hs
    exact ⟨b, hb, hs'.trans hsb⟩
  · rintro ⟨t, ht, ht'⟩
    exact ⟨t, h.attained path ht, ht'⟩

/-! ## The lower bound on every remaining part of the path -/

/-- Take the two-site minimizer and pay its two weighted errors. -/
theorem PairMinimum.pair_le (h : D.PairMinimum T) (huv : D.link u v) (hr : 0 ≤ r) :
    D.pair u v ≤ D.w u * r + D.w v * T u v r := by
  obtain ⟨g, hg, hg', hg₁, hg₂⟩ := (h u v huv r hr).1
  rw [← hg₂]
  exact (binaryPrice_le_risk hg hg' (D.weight u) (D.weight v)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hg₁ (D.weight u)) _)

theorem L_terminal (hb : D.graph.Bounds) (u : V) (r : ℝ) :
    D.L u r ≤ D.right u - D.w u * r := by
  have h := (D.graph.back_sub hb).1 u
  change D.graph.back u ≤ D.right u + -(D.w u * D.ξ u) at h
  unfold L
  linarith only [h]

theorem PairMinimum.L_step (h : D.PairMinimum T) (hb : D.graph.Bounds)
    (huv : D.link u v) (hr : 0 ≤ r) :
    D.L u r ≤ D.gap u v + D.L v (D.ξ v - T u v r) := by
  have hstep := (D.graph.back_sub hb).2 u v huv
  change D.graph.back u ≤ -(D.w u * D.ξ u) + (D.gap u v + D.pair u v) + D.graph.back v
    at hstep
  unfold L
  linarith only [hstep, h.pair_le huv hr]

/-- The terminal unused allowance remains available even in this stronger
form of the bound. -/
theorem PairMinimum.L_run (h : D.PairMinimum T) (hb : D.graph.Bounds)
    (path : (u :: us).IsChain D.link) (hrun : D.remaining T u us r = some t) :
    D.L u r ≤ links D.gap u us + D.right (endSite u us) - D.w (endSite u us) * t := by
  induction us generalizing u r with
  | nil =>
    have heq : r = t := Option.some.inj hrun
    rw [links, endSite, zero_add, ← heq]
    exact L_terminal hb u r
  | cons v vs ih =>
    rw [remaining] at hrun
    split at hrun
    · rename_i hr
      rw [links, endSite]
      linarith only [h.L_step hb path.rel hr, ih path.tail hrun]
    · contradiction

theorem Separate.nonneg (hf : D.Separate u us r) : 0 ≤ r := by
  cases us with
  | nil => exact hf
  | cons v vs =>
    obtain ⟨_, hg, _, hgr, _⟩ := hf
    exact (risk_nonneg hg).trans hgr

theorem PairMinimum.L_bound (h : D.PairMinimum T) (hb : D.graph.Bounds)
    (path : (u :: us).IsChain D.link) (hf : D.Separate u us r) :
    D.L u r ≤ links D.gap u us + D.right (endSite u us) := by
  obtain ⟨t, ht, ht'⟩ := (h.separate_iff path).mp hf
  exact (h.L_run hb path ht).trans (sub_le_self _ (mul_nonneg (D.weight _) ht'))

/-- Split a successful run after any prefix. The suffix starts at the last
site of that prefix with exactly the remaining budget calculated there. -/
theorem split_remaining
    (path : (u :: (us ++ vs)).IsChain D.link)
    (hrun : D.remaining T u (us ++ vs) r = some t) :
    (u :: us).IsChain D.link ∧ (endSite u us :: vs).IsChain D.link ∧
    ∃ b, D.remaining T u us r = some b ∧ D.remaining T (endSite u us) vs b = some t := by
  induction us generalizing u r with
  | nil => exact ⟨.singleton _, path, r, rfl, hrun⟩
  | cons x xs ih =>
    rw [List.cons_append, remaining] at hrun
    split at hrun
    · rename_i hr
      obtain ⟨hx, hlast, b, hb, hb'⟩ := ih path.tail hrun
      exact ⟨.cons_cons path.rel hx, hlast, b, by rwa [remaining, ite_eq_left hr], hb'⟩
    · contradiction

/-- The full statement at an arbitrary site i. The list starts with ξ u.
The end of the prefix u :: us is site i, and vs lists its successors.
The computed budget at i is maximal and L_i bounds the uncorrected
integrals from i onward. -/
theorem PairMinimum.at_site (h : D.PairMinimum T) (hb : D.graph.Bounds)
    (path : (u :: (us ++ vs)).IsChain D.link)
    (hf : D.Separate u (us ++ vs) (D.ξ u)) :
    ∃ b, D.remaining T u us (D.ξ u) = some b ∧ 0 ≤ b ∧
      IsGreatest {s | D.Reaches u us (D.ξ u) s} b ∧
      D.L (endSite u us) b ≤ links D.gap (endSite u us) vs +
        D.right (endSite (endSite u us) vs) := by
  obtain ⟨t, ht, ht'⟩ := (h.separate_iff path).mp hf
  obtain ⟨hp, hs, b, hb₁, hb₂⟩ := split_remaining path ht
  have htail := (h.separate_iff hs).mpr ⟨t, hb₂, ht'⟩
  exact ⟨b, hb₁, htail.nonneg, h.greatest hp hb₁, h.L_bound hb hs htail⟩

theorem L_change (D : Sites V μ) (u : V) (r s : ℝ) :
    D.L u r - D.L u s = D.w u * (s - r) := by
  unfold L
  ring

end Bellman.Sites
