import BFamily

/-! Intrinsic connected components of the low-risk set. All centers,
including singleton components, are exactly its stationary actions.
A complete family recovers every retained site with its type and risk bound. -/
noncomputable section
namespace AppendixB
open AppendixA Set
set_option maxHeartbeats 1450000

def low (g : ℝ → ℝ) := {s | risk g s ≤ 0.34}
def component (g : ℝ → ℝ) (s : ℝ) := connectedComponentIn (low g) s
def Center (g : ℝ → ℝ) (m : ℝ) :=
  m ∈ low g ∧ IsMinOn (risk g) (component g m) m

variable {g : ℝ → ℝ} {I : Type*} {s t x m n z ξ : ℝ} {A : Bool}

theorem component_low (ht : t ∈ component g s) : risk g t ≤ 0.34 :=
  connectedComponentIn_subset (low g) s ht

theorem component_eq_at (ht : t ∈ component g s) : component g s = component g t :=
  connectedComponentIn_eq ht

theorem component_diameter (hg : Estimator g) (ht : t ∈ component g s)
    (hx : x ∈ component g s) : |t-x| < 1.5 := by
  have hi : uIcc t x ⊆ component g s :=
    isPreconnected_connectedComponentIn.ordConnected.uIcc_subset ht hx
  have he := component_low ht
  by_contra! h
  obtain ⟨y,hy,hd⟩ : ∃ y ∈ uIcc t x, |y-t| = 1.5 := by
    rcases le_total t x with a|a
    · rw [abs_of_nonpos (sub_nonpos.mpr a)] at h
      refine ⟨t+1.5,mem_uIcc.mpr (Or.inl ⟨by linarith,by linarith⟩),?_⟩
      rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr a)] at h
      refine ⟨t-1.5,mem_uIcc.mpr (Or.inr ⟨by linarith,by linarith⟩),?_⟩
      rw [abs_of_nonpos (by linarith)]; ring
  have hy' := component_low (hi hy)
  linarith only [he,hy',hg.short_error hd.ge (by linarith)]

theorem same_component (hg : Estimator g) (hs : risk g s ≤ 0.34)
    (ht : risk g t ≤ 0.34) (hd : |s-t| ≤ 3.6) : t ∈ component g s := by
  have hc := (gaussian_separation hg (by linarith) (by linarith) hd).convexOn
  have hl : uIcc s t ⊆ low g := by
    intro y hy
    rw [← segment_eq_uIcc] at hy
    exact (hc.le_max_of_mem_segment left_mem_uIcc right_mem_uIcc hy).trans (max_le hs ht)
  exact isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hl right_mem_uIcc

theorem component_gap (hg : Estimator g) (hs : risk g s ≤ 0.34)
    (ht : risk g t ≤ 0.34) (h : component g s ≠ component g t) : 3.6 < |s-t| :=
  lt_of_not_ge fun hd => h (component_eq_at (same_component hg hs ht hd))

theorem component_set (hg : Estimator g) (hs : risk g s ≤ 0.34) :
    component g s = Icc (s-1.5) (s+1.5) ∩ low g := by
  ext t
  constructor
  · intro ht
    have hd := abs_lt.mp (component_diameter hg ht (mem_connectedComponentIn hs))
    exact ⟨⟨by linarith,by linarith⟩,component_low ht⟩
  · rintro ⟨⟨hl,hu⟩,ht⟩
    exact same_component hg hs ht (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem component_compact (hg : Estimator g) (hs : risk g s ≤ 0.34) :
    IsCompact (component g s) := by
  rw [component_set hg hs]
  have hc : Continuous (risk g) := continuous_iff_continuousAt.mpr
    fun y => (hg.risk_diff y).continuousAt
  exact isCompact_Icc.inter_right (isClosed_le hc continuous_const)

theorem component_interval (hg : Estimator g) (hs : risk g s ≤ 0.34) :
    ∃ a b : ℝ, a ≤ b ∧ b-a < 1.5 ∧ component g s = Icc a b ∧
      StrictConvexOn ℝ (Icc a b) (risk g) := by
  have h := component_compact hg hs
  have ne : (component g s).Nonempty := ⟨s,mem_connectedComponentIn hs⟩
  obtain ⟨a,ha,la⟩ := h.exists_isMinOn ne continuous_id.continuousOn
  obtain ⟨b,hb,ub⟩ := h.exists_isMaxOn ne continuous_id.continuousOn
  have h0 : a ≤ b := la hb
  have hd := component_diameter hg ha hb
  refine ⟨a,b,h0,by linarith [(abs_lt.mp hd).1],?_,?_⟩
  · refine Subset.antisymm (fun _ hy => ⟨la hy,ub hy⟩) ?_
    rw [← uIcc_of_le h0]
    exact isPreconnected_connectedComponentIn.ordConnected.uIcc_subset ha hb
  · exact strict_segment hg (by linarith [component_low ha]) (by linarith [component_low hb])
      (by linarith) h0

theorem center_local (hg : Estimator g) (hc : Center g m) : IsLocalMin (risk g) m := by
  change ∀ᶠ y in nhds m, risk g m ≤ risk g y
  refine Metric.eventually_nhds_iff.mpr ⟨1.5,by norm_num,?_⟩
  intro y hy
  rw [Real.dist_eq,abs_sub_comm] at hy
  rcases le_total (risk g y) 0.34 with he|he
  · exact hc.2 (same_component hg hc.1 he (by linarith))
  · exact (show risk g m ≤ 0.34 from hc.1).trans he

theorem center_iff_stationary (hg : Estimator g) :
    Center g m ↔ risk g m ≤ 0.34 ∧ AppendixA.slope g m = 0 := by
  constructor
  · exact fun hc => ⟨hc.1,(center_local hg hc).hasDerivAt_eq_zero (hg.risk_diff _)⟩
  · rintro ⟨hm,h0⟩
    refine ⟨hm,?_⟩
    intro y hy
    rcases eq_or_ne m y with h|h
    · exact le_of_eq (congrArg (risk g) h)
    · exact (strict_increase hg h0 hm
        (component_diameter hg hy (mem_connectedComponentIn hm)).le h).le

theorem center_iff_local (hg : Estimator g) :
    Center g m ↔ risk g m ≤ 0.34 ∧ IsLocalMin (risk g) m := by
  refine ⟨fun hc => ⟨hc.1,center_local hg hc⟩,?_⟩
  rintro ⟨hm,hl⟩
  exact (center_iff_stationary hg).mpr ⟨hm,hl.hasDerivAt_eq_zero (hg.risk_diff _)⟩

theorem center_strict (hg : Estimator g) (hc : Center g m) (ht : t ∈ component g m)
    (hne : m ≠ t) : risk g m < risk g t :=
  strict_increase hg ((center_iff_stationary hg).mp hc).2 hc.1
    (component_diameter hg ht (mem_connectedComponentIn hc.1)).le hne

theorem component_center (hg : Estimator g) (hs : risk g s ≤ 0.34) :
    ∃! m, m ∈ component g s ∧ IsMinOn (risk g) (component g s) m := by
  obtain ⟨m,hm,hmin⟩ := (component_compact hg hs).exists_isMinOn
    ⟨s,mem_connectedComponentIn hs⟩ (fun y _ => (hg.risk_diff y).continuousAt.continuousWithinAt)
  refine ⟨m,⟨hm,hmin⟩,?_⟩
  rintro n ⟨hn,hmin'⟩
  have hc : Center g m := ⟨component_low hm,by rwa [← component_eq_at hm]⟩
  by_contra hne
  rw [component_eq_at hm] at hn
  exact (center_strict hg hc hn (Ne.symm hne)).not_ge (hmin' hm)

theorem tangent_singleton (hg : Estimator g) (hc : Center g m) (he : risk g m = 0.34) :
    component g m = {m} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_connectedComponentIn hc.1,?_⟩
  intro y hy
  by_contra hne
  linarith only [he,center_strict hg hc hy (Ne.symm hne),component_low hy]

theorem site_iff_center (hg : Estimator g) :
    (∃ a z ξ, Site g m a z ξ) ↔ Center g m := by
  constructor
  · rintro ⟨a,w,r,h⟩
    exact (center_iff_stationary hg).mpr ⟨center_level h,h.1⟩
  · exact fun hc => hg.site (center_local hg hc) hc.1

theorem Family.recovers (Z : Family g I) (hg : Estimator g) (hz : Site g m A z ξ)
    (hk : |z| ≤ 24) : ∃! i, Z.z i = z ∧ Z.A i = A ∧ Z.ξ i = ξ := by
  have hc := (site_iff_center hg).mp ⟨A,z,ξ,hz⟩
  obtain ⟨b,w,r,hw,hi⟩ := Z.covers m (center_local hg hc) hc.1
  obtain ⟨rfl,_,_⟩ := unique_site hw hz
  obtain ⟨i,hi⟩ := hi hk
  obtain ⟨n,hn⟩ := Z.actual i
  have he : n = m := by
    by_contra hh
    have h := (site_spacing hg hn hz hh).1
    rw [hi,sub_self,abs_zero] at h
    norm_num at h
  subst n
  refine ⟨i,unique_site hn hz,?_⟩
  rintro j ⟨hj,_,_⟩
  by_contra hne
  have h := Z.apart j i hne
  rw [hi,hj,sub_self,abs_zero] at h
  norm_num at h

theorem Family.exact_range (Z : Family g I) (hg : Estimator g) : range Z.z = AppendixB.kept g := by
  ext w
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨m,hm⟩ := Z.actual i
    exact ⟨Z.kept i,m,Z.A i,Z.ξ i,hm⟩
  · rintro ⟨hk,m,a,r,hm⟩
    obtain ⟨i,hi,_⟩ := Z.recovers hg hm hk
    exact ⟨i,hi.1⟩

#print axioms component_interval
#print axioms component_gap
#print axioms center_iff_local
#print axioms component_center
#print axioms tangent_singleton
#print axioms Family.recovers
#print axioms Family.exact_range
end AppendixB
