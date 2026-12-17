import MCarryBase
import MScalarRank
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Inverting the state rank in Theorem 3.2. An atomless state law giving
positive mass to every open interval suffices. Outside the open rank
interval the chosen inverse is zero. -/
noncomputable section
namespace MainPaper.Carry
open MeasureTheory ProbabilityTheory MainPaper.Scalar Set Function Filter Topology

structure Quantile (G : Measure ℝ) where
  Q : ℝ → ℝ
  meas : Measurable Q
  cont : ContinuousOn Q U
  strict : StrictMonoOn Q U
  left : ∀ x, Q (rank G x) = x
  right : ∀ u ∈ U, rank G (Q u) = u
  mem : ∀ x, rank G x ∈ U
  map : R.map Q = G
  off : ∀ u ∉ U, Q u = 0
  rank_cont : Continuous (rank G)
  rank_strict : StrictMono (rank G)

theorem rank_strict_of_pos {G : Measure ℝ} [IsProbabilityMeasure G]
    (hp : ∀ a b : ℝ, a < b → 0 < G (Ioo a b)) : StrictMono (rank G) := by
  intro a b hab
  have hi : 0 < G (Iic b \ Iic a) := by
    rw [Iic_sdiff_Iic]
    exact (hp a b hab).trans_le (measure_mono Ioo_subset_Ioc_self)
  have h : 0 < G.real (Iic b \ Iic a) := ENNReal.toReal_pos hi.ne' (measure_ne_top _ _)
  rw [measureReal_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic] at h
  exact sub_pos.mp h

theorem rank_onto (G : Measure ℝ) [IsProbabilityMeasure G] [NullSingletonClass G] :
    U ⊆ range (rank G) := by
  intro u hu
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot G).eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop G).eventually (lt_mem_nhds hu.2)).exists
  apply intermediate_value_univ a b (rank_continuous G)
  rw [rank_eq_cdf]
  exact ⟨ha.le,hb.le⟩

theorem rank_interior {G : Measure ℝ} [IsProbabilityMeasure G] (hm : StrictMono (rank G))
    (x : ℝ) : rank G x ∈ U := by
  obtain ⟨a,ha⟩ := exists_lt x
  obtain ⟨b,hb⟩ := exists_gt x
  have ha' := hm ha
  have hb' := hm hb
  rw [rank_eq_cdf] at ha' hb' ⊢
  exact ⟨(cdf_nonneg G a).trans_lt ha', hb'.trans_le (cdf_le_one G b)⟩

private theorem inverse_cont {G : Measure ℝ} {Q : ℝ → ℝ}
    (hm : StrictMono (rank G)) (he : ∀ u ∈ U, rank G (Q u) = u) : ContinuousOn Q U := by
  intro u hu
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have ha' : rank G a < u := (hm ha).trans_eq (he u hu)
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha')] with v hv hv'
    exact hm.lt_iff_lt.mp ((show rank G a < v from hv').trans_eq (he v hv).symm)
  · intro b hb
    have hb' : u < rank G b := (he u hu).symm.trans_lt (hm hb)
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb')] with v hv hv'
    exact hm.lt_iff_lt.mp ((he v hv).trans_lt hv')

def quantile (G : Measure ℝ) [IsProbabilityMeasure G] [NullSingletonClass G]
    (hp : ∀ a b : ℝ, a < b → 0 < G (Ioo a b)) : Quantile G := by
  let Q := U.indicator (invFun (rank G))
  have hm := rank_strict_of_pos hp
  have hmem := rank_interior hm
  have hl (x : ℝ) : Q (rank G x) = x := by
    unfold Q
    rw [indicator_of_mem (hmem x)]
    exact leftInverse_invFun hm.injective x
  have hr (u : ℝ) (hu : u ∈ U) : rank G (Q u) = u := by
    unfold Q
    rw [indicator_of_mem hu]
    exact invFun_eq (rank_onto G hu)
  have hc := inverse_cont hm hr
  have ho (u : ℝ) (hu : u ∉ U) : Q u = 0 := indicator_of_notMem hu _
  have hQ : Measurable Q := by
    apply measurable_of_restrict_of_restrict_compl U_meas hc.domRestrict.measurable
    rw [show Uᶜ.domRestrict Q = fun _ => (0 : ℝ) from funext fun u => ho u u.2]
    exact measurable_const
  refine ⟨Q,hQ,hc,?_,hl,hr,hmem,?_,ho,rank_continuous G,hm⟩
  · intro u hu v hv huv
    exact hm.lt_iff_lt.mp ((hr u hu).trans_lt (huv.trans_eq (hr v hv).symm))
  · have hR : R = G.map (rank G) := (rank_uniform G).symm
    rw [hR,Measure.map_map hQ (rank_meas G),show Q ∘ rank G = id from funext hl,Measure.map_id]

theorem density_intervals {G : Measure ℝ} {γ : ℝ → ℝ} (hc : Continuous γ)
    (hp : ∀ x, 0 < γ x) (he : G = volume.withDensity (fun x => ENNReal.ofReal (γ x))) :
    ∀ a b : ℝ, a < b → 0 < G (Ioo a b) := by
  have hpos : {x | ENNReal.ofReal (γ x) ≠ 0} = univ :=
    eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne'
  intro a b hab
  rw [he, pos_iff_ne_zero, ne_eq, withDensity_apply_eq_zero hc.measurable.ennreal_ofReal,
    hpos,univ_inter,Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

def quantile_density (G : Measure ℝ) [IsProbabilityMeasure G] {γ : ℝ → ℝ}
    (hc : Continuous γ) (hp : ∀ x, 0 < γ x)
    (he : G = volume.withDensity (fun x => ENNReal.ofReal (γ x))) : Quantile G := by
  have : NullSingletonClass G := by rw [he]; infer_instance
  exact quantile G (density_intervals hc hp he)

#print axioms quantile
#print axioms quantile_density
end MainPaper.Carry
