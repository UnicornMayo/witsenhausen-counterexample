import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A scalar response threshold for Corollary 3.4. Only pointwise best
responses are used. At a tie no convention on the selected action is needed. -/
noncomputable section
namespace MainPaper.Response
open Set Function Filter Topology
set_option maxHeartbeats 1400000

def Minimum (a : ℝ) (e : ℝ → ℝ) (x s : ℝ) : Prop :=
  ∀ t, a*(s-x)^2 + e s ≤ a*(t-x)^2 + e t

def lower (a : ℝ) (e : ℝ → ℝ) (m : ℝ) :=
  {x | ∃ s, Minimum a e x s ∧ s < m}

def cut (a : ℝ) (e : ℝ → ℝ) (m : ℝ) := sSup (lower a e m)

variable {a x y s t m : ℝ} {e : ℝ → ℝ}

theorem order (ha : 0 < a) (hx : Minimum a e x s) (hy : Minimum a e y t)
    (hxy : x < y) : s ≤ t := by
  by_contra! h
  linarith only [hx t,hy s,mul_pos (mul_pos ha (sub_pos.mpr hxy)) (sub_pos.mpr h)]

theorem best_mono (ha : 0 < a) {S : ℝ → ℝ} (hS : ∀ x, Minimum a e x (S x)) :
    Monotone S := by
  intro x y h
  rcases h.eq_or_lt with he|hlt
  · rw [he]
  exact order ha (hS x) (hS y) hlt

theorem sublevel (ha : 0 < a) (hn : ∀ s, 0 ≤ e s)
    (hv : a*(s-x)^2 + e s ≤ a*(0-x)^2 + e 0) :
    |s| ≤ |x| + ((a*(0-x)^2 + e 0)/a + 1) := by
  have hh : (s-x)^2 ≤ (a*(0-x)^2 + e 0)/a := by
    rw [le_div_iff₀ ha,mul_comm]
    exact (le_add_of_nonneg_right (hn s)).trans hv
  rw [abs_le]
  constructor <;> nlinarith only [hh, le_abs_self x, neg_le_abs x,
    sq_nonneg (s-x-1),sq_nonneg (s-x+1)]

theorem exists_min (ha : 0 < a) (hn : ∀ s, 0 ≤ e s) (hc : Continuous e) (x : ℝ) :
    ∃ s, Minimum a e x s := by
  let C := fun s => a*(s-x)^2 + e s
  let M := |x| + ((a*(0-x)^2 + e 0)/a + 1)
  have h0 : (0 : ℝ) ∈ Icc (-M) M := abs_le.mp (sublevel (x := x) (s := 0) ha hn le_rfl)
  have hC : Continuous C := (continuous_const.mul ((continuous_id'.sub continuous_const).pow 2)).add hc
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn ⟨0,h0⟩ hC.continuousOn
  refine ⟨s, fun t => ?_⟩
  rcases le_total (C t) (C 0) with h|h
  · exact hs (abs_le.mp (sublevel ha hn h))
  exact (hs h0).trans h

theorem best_exists (ha : 0 < a) (hn : ∀ s, 0 ≤ e s) (hc : Continuous e) :
    ∃ S : ℝ → ℝ, ∀ x, Minimum a e x (S x) := by
  choose S hS using exists_min ha hn hc
  exact ⟨S,hS⟩

theorem bound_right (ha : 0 < a) (hy : ∃ t, Minimum a e y t ∧ m < t) :
    y ∈ upperBounds (lower a e m) := by
  obtain ⟨t,ht,hm⟩ := hy
  rintro x ⟨s,hs,hl⟩
  exact le_of_not_gt fun h => hm.not_ge ((order ha ht hs h).trans hl.le)

theorem cut_bounds (ha : 0 < a) (hx : ∃ s, Minimum a e x s ∧ s < m)
    (hy : ∃ t, Minimum a e y t ∧ m < t) : x ≤ cut a e m ∧ cut a e m ≤ y :=
  ⟨le_csSup (s := lower a e m) ⟨y,bound_right ha hy⟩ hx,
    csSup_le (s := lower a e m) ⟨x,hx⟩ (bound_right ha hy)⟩

theorem min_limit {ι : Type} {L : Filter ι} [L.NeBot] {X V : ι → ℝ}
    (hc : Continuous e) (hX : Tendsto X L (𝓝 x)) (hV : Tendsto V L (𝓝 s))
    (h : ∀ i, Minimum a e (X i) (V i)) : Minimum a e x s := by
  intro t
  have ht : Tendsto (fun _ : ι => t) L (𝓝 t) := tendsto_const_nhds
  have ha : Tendsto (fun _ : ι => a) L (𝓝 a) := tendsto_const_nhds
  exact le_of_tendsto_of_tendsto
    ((ha.mul ((hV.sub hX).pow 2)).add ((hc.tendsto s).comp hV))
    ((ha.mul ((ht.sub hX).pow 2)).add (tendsto_const_nhds (x := e t)))
    (Eventually.of_forall fun i => h i t)

/-- If the midpoint is nowhere optimal, all minimizing selections
jump across it at the common threshold. -/
theorem crossing (ha : 0 < a) (hc : Continuous e)
    (hx : ∃ s, Minimum a e x s ∧ s < m) (hy : ∃ t, Minimum a e y t ∧ m < t)
    (hno : ∀ z, ¬ Minimum a e z m) {S : ℝ → ℝ} (hS : ∀ z, Minimum a e z (S z)) :
    ∀ z, (leftLim S z < m ∧ m < rightLim S z) ↔ z = cut a e m := by
  let p := cut a e m
  have hmono := best_mono ha hS
  have hl : leftLim S p < m := by
    have he : leftLim S p ≤ m := by
      apply le_of_tendsto (hmono.tendsto_leftLim p)
      filter_upwards [@self_mem_nhdsWithin _ _ p (Iio p)] with u hu
      obtain ⟨v,⟨s,hs,hsm⟩,huv⟩ := exists_lt_of_lt_csSup
        (show (lower a e m).Nonempty from ⟨x,hx⟩) hu
      exact (order ha (hS u) hs huv).trans hsm.le
    exact he.lt_of_ne fun hh => hno p (hh ▸ min_limit hc
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (hmono.tendsto_leftLim p) hS)
  have hr : m < rightLim S p := by
    have he : m ≤ rightLim S p := by
      apply ge_of_tendsto (hmono.tendsto_rightLim p)
      filter_upwards [@self_mem_nhdsWithin _ _ p (Ioi p)] with u hu
      exact le_of_not_gt fun h => (show p < u from hu).not_ge
        (le_csSup (s := lower a e m) ⟨y,bound_right ha hy⟩ ⟨_,hS u,h⟩)
    exact he.lt_of_ne fun hh => hno p (hh.symm ▸ min_limit hc
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (hmono.tendsto_rightLim p) hS)
  intro z
  constructor
  · rintro ⟨hl',hr'⟩
    rcases lt_trichotomy z p with h|h|h
    · exact False.elim (hr'.not_ge ((hmono.rightLim_le_leftLim h).trans hl.le))
    · exact h
    exact False.elim (hr.not_ge ((hmono.rightLim_le_leftLim h).trans hl'.le))
  · rintro rfl
    exact ⟨hl,hr⟩

#print axioms best_exists
#print axioms crossing
end MainPaper.Response
