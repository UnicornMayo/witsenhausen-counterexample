import MCarryBase
import Mathlib.Topology.Order.LeftRightLim

/-! The Stieltjes measure on open ranks for Theorem 3.2.
Push forward Lebesgue measure of action levels by the generalized inverse.
Restricting to open ranks discards the endpoint fibers, which can have
infinite mass. No global boundedness or absolute continuity is required. -/
noncomputable section
namespace MainPaper.Carry
open MeasureTheory Set Filter Topology Function

private def cut (T : ℝ → ℝ) (s : ℝ) := insert 0 {u ∈ U | T u < s}

def r (T : ℝ → ℝ) (s : ℝ) := sSup (cut T s)

def dT (T : ℝ → ℝ) := (volume.map (r T)).restrict U

instance dT_sfinite (T : ℝ → ℝ) : SFinite (dT T) := by
  unfold dT
  infer_instance

variable {T : ℝ → ℝ} {p q u : ℝ}

theorem sfinite (_hm : MonotoneOn T U)
    (_hr : ∀ u ∈ U, ContinuousWithinAt T (Ici u) u) : SFinite (dT T) :=
  inferInstance

private theorem cut_bdd (T : ℝ → ℝ) (s : ℝ) : BddAbove (cut T s) := by
  refine ⟨1, ?_⟩
  rintro x (rfl | ⟨hx,_⟩)
  · exact zero_le_one
  exact hx.2.le

theorem r_mono (T : ℝ → ℝ) : Monotone (r T) := by
  intro s t hst
  apply csSup_le_csSup (cut_bdd T t) ⟨0, Or.inl rfl⟩
  rintro x (rfl | ⟨hx,h⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨hx, h.trans_le hst⟩

theorem r_nonneg (T : ℝ → ℝ) (s : ℝ) : 0 ≤ r T s :=
  le_csSup (cut_bdd T s) (Or.inl rfl)

theorem r_le (hm : MonotoneOn T U) (hr : ∀ u ∈ U, ContinuousWithinAt T (Ici u) u)
    (hu : u ∈ U) {s : ℝ} : r T s ≤ u ↔ s ≤ T u := by
  constructor
  · intro h
    by_contra! hs
    have ht : Tendsto T (𝓝[>] u) (𝓝 (T u)) := (hr u hu).mono Ioi_subset_Ici_self
    have hI : ∀ᶠ x in 𝓝[>] u, x ∈ Ioo u 1 := Ioo_mem_nhdsGT hu.2
    have hT : ∀ᶠ x in 𝓝[>] u, T x < s := ht.eventually (gt_mem_nhds hs)
    obtain ⟨x,hx,hxs⟩ := (hI.and hT).exists
    exact hx.1.not_ge ((le_csSup (cut_bdd T s)
      (Or.inr ⟨⟨hu.1.trans hx.1,hx.2⟩,hxs⟩)).trans h)
  intro h
  apply csSup_le (s := cut T s) ⟨0, Or.inl rfl⟩
  rintro x (rfl | ⟨hx,hxs⟩)
  · exact hu.1.le
  exact le_of_not_gt fun hux => hxs.not_ge (h.trans (hm hu hx hux.le))

/-- The left limit depends only on the open-rank part of the function. -/
theorem left_lub (hm : MonotoneOn T U) (hu : u ∈ U) :
    IsLUB (T '' Ioo 0 u) (leftLim T u) := by
  have hn : (T '' Ioo 0 u).Nonempty := (nonempty_Ioo.mpr hu.1).image _
  have hb : BddAbove (T '' Ioo 0 u) := by
    refine ⟨T u, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hm ⟨hx.1,hx.2.trans hu.2⟩ hu hx.2.le
  have ht : Tendsto T (𝓝[<] u) (𝓝 (sSup (T '' Ioo 0 u))) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨_,⟨x,hx,rfl⟩,hax⟩ := exists_lt_of_lt_csSup hn ha
      filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
      exact hax.trans_le (hm ⟨hx.1,hx.2.trans hu.2⟩
        ⟨hx.1.trans hy.1,hy.2.trans hu.2⟩ hy.1.le)
    · intro b hb'
      filter_upwards [Ioo_mem_nhdsLT hu.1] with y hy
      exact (le_csSup hb ⟨y,hy,rfl⟩).trans_lt hb'
  rw [leftLim_eq_of_tendsto ht]
  exact isLUB_csSup hn hb

theorem left_le (hm : MonotoneOn T U) (hu : u ∈ U) : leftLim T u ≤ T u := by
  apply (left_lub hm hu).2
  rintro _ ⟨x,hx,rfl⟩
  exact hm ⟨hx.1,hx.2.trans hu.2⟩ hu hx.2.le

variable (hm : MonotoneOn T U) (hr : ∀ u ∈ U, ContinuousWithinAt T (Ici u) u)
include hm hr

theorem mass_raw (hp : p ∈ U) (hq : q ∈ U) (_hle : p ≤ q) :
    dT T (Ioc p q) = ENNReal.ofReal (T q - T p) := by
  have he : r T ⁻¹' Ioc p q = Ioc (T p) (T q) := by
    ext s
    simp only [mem_preimage,mem_Ioc,← not_le, r_le hm hr hp, r_le hm hr hq]
  rw [dT,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc p q ⊆ U from Ioc_subset_Ioo hp.1.le hq.2),
    Measure.map_apply (r_mono T).measurable measurableSet_Ioc,he,Real.volume_Ioc]

theorem mass (hp : p ∈ U) (hq : q ∈ U) (hle : p ≤ q) :
    (dT T).real (Ioc p q) = T q - T p := by
  rw [Measure.real,mass_raw hm hr hp hq hle, ENNReal.toReal_ofReal (sub_nonneg.mpr (hm hp hq hle))]

theorem finite_Ioc (hp : p ∈ U) (hq : q ∈ U) : dT T (Ioc p q) ≠ ⊤ := by
  rcases le_total p q with h|h
  · rw [mass_raw hm hr hp hq h]
    exact ENNReal.ofReal_ne_top
  simp [Ioc_eq_empty_of_le h]

theorem finite_Icc (hp : p ∈ U) (hq : q ∈ U) : dT T (Icc p q) ≠ ⊤ := by
  obtain ⟨a,ha,hap⟩ := exists_between hp.1
  have hau : a ∈ U := ⟨ha,hap.trans hp.2⟩
  exact measure_ne_top_of_subset (s := Ioc a q) (fun _ hx => ⟨hap.trans_le hx.1,hx.2⟩)
    (finite_Ioc hm hr hau hq)

theorem finite_compact {K : Set ℝ} (hc : IsCompact K) (hk : K ⊆ U) : dT T K ≠ ⊤ := by
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨a,ha⟩ := hc.exists_isLeast h
  obtain ⟨b,hb⟩ := hc.exists_isGreatest h
  exact measure_ne_top_of_subset (s := Icc a b) (fun _ hx => ⟨ha.2 hx, hb.2 hx⟩)
    (finite_Icc hm hr (hk ha.1) (hk hb.1))

/-- The action levels assigned to a jump fill exactly the jump interval,
up to the possible inclusion of its lower endpoint. -/
theorem atom_raw (hu : u ∈ U) :
    dT T {u} = ENNReal.ofReal (T u - leftLim T u) := by
  have hl := left_lub hm hu
  have hlo : Ioc (leftLim T u) (T u) ⊆ r T ⁻¹' {u} := by
    intro s hs
    change r T s = u
    apply le_antisymm ((r_le hm hr hu).mpr hs.2)
    by_contra! hsu
    obtain ⟨v,hv,hvu⟩ := exists_between hsu
    have hv₀ : 0 < v := (r_nonneg T s).trans_lt hv
    have hvU : v ∈ U := ⟨hv₀,hvu.trans hu.2⟩
    exact hs.1.not_ge (((r_le hm hr hvU).mp hv.le).trans
      (hl.1 ⟨v,⟨hv₀,hvu⟩,rfl⟩))
  have hhi : r T ⁻¹' {u} ⊆ Icc (leftLim T u) (T u) := by
    intro s hs
    change r T s = u at hs
    refine ⟨hl.2 ?_, (r_le hm hr hu).mp hs.le⟩
    rintro _ ⟨v,hv,rfl⟩
    have hvU : v ∈ U := ⟨hv.1,hv.2.trans hu.2⟩
    by_contra! hvs
    exact hv.2.not_ge (hs.ge.trans ((r_le hm hr hvU).mpr hvs.le))
  rw [dT,Measure.restrict_apply (measurableSet_singleton u),
    inter_eq_self_of_subset_left (singleton_subset_iff.mpr hu),
    Measure.map_apply (r_mono T).measurable (measurableSet_singleton u)]
  exact le_antisymm ((measure_mono hhi).trans_eq Real.volume_Icc)
    (Real.volume_Ioc.symm.trans_le (measure_mono hlo))

theorem atom (hu : u ∈ U) : (dT T).real {u} = T u - leftLim T u := by
  rw [Measure.real, atom_raw hm hr hu, ENNReal.toReal_ofReal (sub_nonneg.mpr (left_le hm hu))]

#print axioms mass
#print axioms atom
#print axioms finite_compact
end MainPaper.Carry
