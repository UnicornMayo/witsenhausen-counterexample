import CPlacement
import Mathlib.Analysis.Convex.Continuous

/-! The physical comparison, from the local cost assumption through the
signed edge prices to the once-per-path margin. -/
noncomputable section
namespace GridTransfer
open WitsExt MeasureTheory
open AppendixA (risk Estimator)
set_option maxHeartbeats 1500000

variable {Ω N : Type*} [Fintype Ω] [Fintype N] {η ν₀ a : ℝ} {n : ℕ}
variable {B : Book Ω (Fin (n+1)) (Fin n) η ν₀}
variable {P : Path B a} {g : ℝ → ℝ} {l : Fin (n+1) → ℝ → ℝ}

theorem continuous_value (ha : 0 < a) (hg : Estimator g) :
    Continuous (Gap.H a (risk g)) := by
  have he := continuous_iff_continuousAt.mpr (fun s => (hg.risk_diff s).continuousAt)
  have hc := continuousOn_univ.mp
    ((Gap.value_concave ha he (AppendixA.risk_nonneg g)).continuousOn isOpen_univ)
  simpa only [Pi.add_def,sub_add_cancel] using hc.add (show Continuous (fun x : ℝ => a*x^2) by fun_prop)

theorem mesh_integrable {h : ℝ} {nodes : N → ℝ} {hat : N → ℝ → ℝ}
    {G : Measure ℝ} [IsFiniteMeasure G]
    (hx : ∀ᵐ x ∂G, Nonempty (P.Mesh nodes x h (fun i => hat i x)))
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f G := by
  obtain ⟨L,hL⟩ := (Set.finite_range nodes).bddBelow
  obtain ⟨U,hU⟩ := (Set.finite_range nodes).bddAbove
  have hh : ∀ᵐ x ∂G, x ∈ Set.Icc (L-h) (U+h) := by
    filter_upwards [hx] with x hx
    obtain ⟨m⟩ := hx
    obtain ⟨hl,hr⟩ := abs_le.mp (m.draw.bounds false)
    exact ⟨by linarith only [hr,hL (Set.mem_range_self (m.idx false))],
      by linarith only [hl,hU (Set.mem_range_self (m.idx false))]⟩
  rw [← Measure.restrict_eq_self_of_ae_mem hh]
  exact hf.continuousOn.integrableOn_compact isCompact_Icc

/-- The positions, local prices and radii used by the two appendices
agree exactly on the retained list. The other sites pass the omission test. -/
structure LocalModel (P : Path B a) (g : ℝ → ℝ) (I : Set ℝ) where
  all : Set ℝ
  localCost : ℝ → ℝ → ℝ
  ι : ℝ → Type*
  family : ∀ z, Gap.Family (ι z)
  R : ℝ → ℝ
  d₀ : ℝ
  L : ℝ
  hd : 0 < d₀
  large : P.cap-P.c ≤ a*d₀^2
  slope : 4*a*(P.cap-P.c) ≤ L^2
  gap : P.gap = (2*P.c-P.cap)/L
  site : ∀ i x, localCost (P.z i) x = P.site i (P.z i) (B.xi i) x
  radii : ∀ i, P.R i = R (P.z i)
  geometry : Gap.Sites (risk g) a P.c P.cap d₀ all P.positions
  price : Gap.Radius family g P.positions R P.c P.cap d₀ L
  bound : ∀ x ∈ I, ∀ s, Gap.Minimizes a (risk g) x s → ∀ z ∈ all,
    |s-z| ≤ d₀ → min P.cap (localCost z x) ≤ Gap.H a (risk g) x
  omission : ∀ z ∈ all, z ∉ P.positions → ∀ v ∈ I, P.cap ≤ localCost z v

variable {I : Set ℝ}

theorem LocalModel.active (u : LocalModel P g I) (m : Matched P l) (hg : Estimator g)
    (ha : 0 < a) (hη : 0 < η) {x : ℝ} (hx : x ∈ I) :
    P.Active x (Gap.H a (risk g) x) := by
  rcases le_or_gt P.cap (Gap.H a (risk g) x) with hc|hc
  · exact .cap hc
  by_cases ht : ∃ z, Gap.Incident P.positions x z ∧ u.localCost z x ≤ Gap.H a (risk g) x
  · obtain ⟨z,hz,h⟩ := ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz.1
    rw [u.site] at h
    exact .site i (incident_of_mem hz) h
  have he := continuous_iff_continuousAt.mpr (fun s => (hg.risk_diff s).continuousAt)
  obtain ⟨s,hs⟩ := Gap.minimum_exists ha he (AppendixA.risk_nonneg g) x
  have hb := Gap.gap_criterion ha u.hd u.large hg.measurable (Gap.loss_int Gap.one hg s)
    u.geometry u.price (u.bound x hx s hs) u.omission hx hs hc
    (fun z hz => lt_of_not_ge fun hh => ht ⟨z,hz,hh⟩)
  rw [hs.value] at hc ⊢
  exact m.active hb hg ha hη u.price.slope u.slope u.gap u.radii hc

theorem physical_grid_transfer (u : LocalModel P g I) (m : Matched P l) (hg : Estimator g)
    (hi : ∀ i, Integrable (MainPaper.Budget.err l (targets P.z) i g))
    (hb : ∀ i, MainPaper.Budget.risk l (targets P.z) i g ≤ B.xi i)
    (G : Measure ℝ) [IsFiniteMeasure G] (hG : G.real Set.univ ≤ 1)
    {h q : ℝ} (ha : 0 < a) (hη : 0 < η) (hν : 0 ≤ ν₀) (hq : 0 ≤ q)
    (nodes mass : N → ℝ) (hat : N → ℝ → ℝ)
    (f : Ω × (Fin (n+1) → Bool) → N → ℝ)
    (hhat : ∀ i, Integrable (hat i) G)
    (hmass : ∀ i, 0 ≤ mass i ∧ mass i ≤ ∫ x, hat i x ∂G)
    (hfloor : ∀ o i, -q ≤ f o i)
    (hn : ∀ o i, P.Tests o (nodes i) (f o i) (Incident (P.Z o.1) (nodes i)))
    (hx : ∀ᵐ x ∂G, x ∈ I ∧ Nonempty (P.Mesh nodes x h (fun i => hat i x))) :
    B.law.avg (adjusted B a h q mass f) ≤ ∫ x, Gap.H a (risk g) x ∂G := by
  refine grid_transfer_estimator m hg.measurable hi hb G hG ha.le hη hν hq nodes mass hat f
    (mesh_integrable (hx.mono fun _ hh => hh.2) (continuous_value ha hg))
    hhat hmass hfloor hn ?_
  exact hx.mono fun _ hh => ⟨u.active m hg ha hη hh.1,hh.2⟩
end GridTransfer
