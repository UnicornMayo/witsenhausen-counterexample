import CPhysical
import CActual

/-! At a mesh node equal to a rounded site, use the site price alone.
For the empty path its undeducted cost is exactly c times the rounded mass. -/
noncomputable section
namespace GridTransfer
open WitsExt MeasureTheory Finset
open AppendixA (risk Estimator)
set_option maxHeartbeats 1300000
variable {Ω I E : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
variable {η ν a : ℝ} {B : Book Ω I E η ν} (P : Path B a)

lemma near_cap {L c z x S : ℝ} (ha : 0 ≤ a) (h : L+a*η^2 < c)
    (hx : |z-x| ≤ η) (hs : S ≤ a*(x-z)^2+L) : S < c := by
  rw [abs_sub_comm] at hx
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh
  linarith only [hs,h,mul_le_mul_of_nonneg_left hh ha]

namespace Path

/-- At an actual site it suffices to check its own price. All other
tests are needed only off the sites. -/
def Node (u : Ω × (I → Bool)) (x f : ℝ) : Prop :=
  (∀ i, P.Z u.1 i = x → f ≤ P.onSite u i x) ∧
  ((∀ i, P.Z u.1 i ≠ x) → P.Tests u x f (Incident (P.Z u.1) x))

structure RoundedSites : Prop where
  near : ∀ u i, P.onSite u i (P.Z u.1 i) ≤ P.c
  far : ∀ u i x, P.sep-η ≤ |P.Z u.1 i-x| → P.c ≤ P.onSite u i x

variable {P}
lemma RoundedSites.closed_tests (h : P.RoundedSites) (ha : 0 ≤ a) (hη : 0 < η)
    {u : Ω × (I → Bool)} {x f : ℝ} (hn : P.Node u x f) :
    P.Tests u x f (Incident (P.Z u.1) x) := by
  by_cases ht : ∃ i, P.Z u.1 i = x
  · obtain ⟨i,rfl⟩ := ht
    have hi := hn.1 i rfl
    have hc := hi.trans (h.near u i)
    have hh (y : ℝ) := hc.trans (le_add_of_nonneg_right
      (mul_nonneg ha (sq_nonneg (y-P.Z u.1 i))))
    refine ⟨hc.trans P.hcap,fun _ => hc,?_,fun _ y _ _ _ _ _ => hh y,
      fun _ y _ _ _ _ _ => hh y⟩
    intro j _
    by_cases he : i = j
    · subst j; exact hi
    apply hc.trans
    apply h.far
    rcases lt_or_gt_of_ne (P.distinct.ne he) with hj|hj
    · linarith only [hη,P.after u.1 _ _ hj,le_abs_self (P.Z u.1 j-P.Z u.1 i)]
    linarith only [hη,P.after u.1 _ _ hj,neg_le_abs (P.Z u.1 j-P.Z u.1 i)]
  exact hn.2 (fun i h => ht ⟨i,h⟩)
end Path

section Empty

variable {c C d₀ x : ℝ} {g : ℝ → ℝ} {all J : Set ℝ} {localCost : ℝ → ℝ → ℝ}

lemma empty_bound (ha : 0 < a) (hcap : c ≤ C) (hd : 0 < d₀)
    (hgap : C-c ≤ a*d₀^2) (hg : Estimator g)
    (hz : Gap.Sites (risk g) a c C d₀ all ∅)
    (hloc : ∀ s, Gap.Minimizes a (risk g) x s → ∀ z ∈ all,
      |s-z| ≤ d₀ → min C (localCost z x) ≤ Gap.H a (risk g) x)
    (hom : ∀ z ∈ all, ∀ v ∈ J, C ≤ localCost z v) (hx : x ∈ J) :
    c ≤ Gap.H a (risk g) x := by
  rcases le_or_gt C (Gap.H a (risk g) x) with h|h
  · exact hcap.trans h
  have he := continuous_iff_continuousAt.mpr (fun s => (hg.risk_diff s).continuousAt)
  obtain ⟨s,hs⟩ := Gap.minimum_exists ha he (AppendixA.risk_nonneg g) x
  have hh := Gap.location ha (AppendixA.risk_nonneg g) hd hgap hz (hloc s hs)
    (fun z hz _ => hom z hz) hx hs.value h
    (fun z hi => False.elim (notMem_empty z hi.1))
  rw [hs.value]
  exact hh.high.le.trans (le_add_of_nonneg_left (mul_nonneg ha.le (sq_nonneg _)))

/-- No site or edge deductions occur on the empty path. -/
theorem empty_transfer {N : Type*} [Fintype N] {G : Measure ℝ} [IsFiniteMeasure G]
    {mass : N → ℝ} {H : ℝ → ℝ} {q h : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hq : 0 ≤ q) (hG : G.real Set.univ ≤ 1)
    (hm : ∑ i, mass i ≤ G.real Set.univ)
    (hi : Integrable H G) (hh : ∀ᵐ x ∂G, c ≤ H x) (η : ℝ) :
    c*(∑ i, mass i) - margin a η h q (∑ i, mass i) ≤ ∫ x, H x ∂G := by
  have hb := integral_mono_ae (integrable_const c) hi hh
  rw [integral_const,smul_eq_mul,mul_comm] at hb
  have hn : 0 ≤ margin a η h q (∑ i, mass i) :=
    add_nonneg (mul_nonneg hq (sub_nonneg.mpr (hm.trans hG))) (by positivity)
  exact (sub_le_self _ hn).trans ((mul_le_mul_of_nonneg_left hm hc).trans hb)

end Empty
end GridTransfer
