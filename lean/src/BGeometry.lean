import BProjected
import ALocal
import BLinear

/-! Geometry of a complete family of retained comparison sites.
The convention at a site assigns the initial state to the interval on its right. -/
noncomputable section
namespace AppendixB
open AppendixA Set
set_option maxHeartbeats 1200000
variable {g : ℝ → ℝ} {s x : ℝ} {I : Type*}

structure Family (g : ℝ → ℝ) (I : Type*) where
  z : I → ℝ
  A : I → Bool
  ξ : I → ℝ
  actual : ∀ i, ∃ m, Site g m (A i) (z i) (ξ i)
  kept : ∀ i, |z i| ≤ 24
  apart : ∀ i j, i ≠ j → 3.6 < |z i-z j|
  covers : ∀ m, IsLocalMin (risk g) m → risk g m ≤ 0.34 →
    ∃ a w r, Site g m a w r ∧ (|w| ≤ 24 → ∃ i, z i = w)

def Left (z : I → ℝ) (x : ℝ) (i : I) :=
  z i ≤ x ∧ ∀ j, z j ≤ x → z j ≤ z i

def Right (z : I → ℝ) (x : ℝ) (i : I) :=
  x < z i ∧ ∀ j, x < z j → z i ≤ z j

def Incident (z : I → ℝ) (x : ℝ) (i : I) := Left z x i ∨ Right z x i

theorem left_exists [Fintype I] {z : I → ℝ} (h : ∃ j, z j ≤ x) :
    ∃ i, Left z x i := by
  classical
  obtain ⟨j,hj⟩ := h
  let U := Finset.univ.filter fun i => z i ≤ x
  obtain ⟨i,hi,hu⟩ := Finset.exists_max_image U z ⟨j,by simp [U,hj]⟩
  exact ⟨i,(Finset.mem_filter.mp hi).2,fun k hk => hu k (by simp [U,hk])⟩

theorem right_exists [Fintype I] {z : I → ℝ} (h : ∃ j, x < z j) :
    ∃ i, Right z x i := by
  classical
  obtain ⟨j,hj⟩ := h
  let U := Finset.univ.filter fun i => x < z i
  obtain ⟨i,hi,hu⟩ := Finset.exists_min_image U z ⟨j,by simp [U,hj]⟩
  exact ⟨i,(Finset.mem_filter.mp hi).2,fun k hk => hu k (by simp [U,hk])⟩

theorem low_center (hg : Estimator g) (h : risk g s ≤ 0.34) :
    ∃ m, IsLocalMin (risk g) m ∧ risk g m ≤ 0.34 ∧ |s-m| < 1.5 := by
  have hc : Continuous (risk g) := continuous_iff_continuousAt.mpr
    fun y => (hg.risk_diff y).continuousAt
  have hs : s ∈ Icc (s-1.5) (s+1.5) := ⟨by linarith,by linarith⟩
  obtain ⟨m,hm,hl⟩ := isCompact_Icc.exists_isMinOn ⟨s,hs⟩ hc.continuousOn
  have hp : risk g m ≤ 0.34 := (hl hs).trans h
  have hd : |s-m| < 1.5 := by
    by_contra! hh
    have hu : |s-m| ≤ 2.15 := abs_le.mpr ⟨by linarith [hm.2],by linarith [hm.1]⟩
    linarith only [hg.short_error hh hu,h,hp]
  refine ⟨m,hl.isLocalMin ?_,hp,hd⟩
  rw [abs_lt] at hd
  exact Icc_mem_nhds (by linarith) (by linarith)

theorem control_small (hc : cost g x s < 0.48) : |x-s| < 3.6 := by
  unfold cost at hc
  by_contra! h
  have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.6) h 2
  rw [sq_abs] at h'
  linarith only [risk_nonneg g s,hc,h']

theorem risk_small (hc : cost g x s < 0.48) : risk g s < 0.48 := by
  unfold cost at hc
  linarith only [hc,sq_nonneg (s-x)]

theorem control_close (hc : cost g x s < 0.48) (he : 0.34 ≤ risk g s) :
    |x-s| < Real.sqrt ((0.48-0.34)/(1/25)) ∧ |x-s| < 2 := by
  unfold cost at hc
  constructor
  · rw [Real.lt_sqrt (abs_nonneg _),sq_abs]
    linarith
  · by_contra! h
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 2
    rw [sq_abs] at h'
    linarith

namespace Family
variable (Z : Family g I)

theorem retained (hg : Estimator g) (hx : |x| ≤ 20) (hs : Minimum g x s)
    (hc : cost g x s < 0.48) (he : risk g s ≤ 0.34) : ∃ i, |s-Z.z i| < 1.5 := by
  obtain ⟨m,hl,hp,hd⟩ := low_center hg he
  obtain ⟨a,w,r,hw,hk⟩ := Z.covers m hl hp
  have h' : |s-w| ≤ 1.65 := by linarith only [hd,hw.displacement,abs_sub_le s m w]
  have hdw : |s-w| < 1.5 := by
    have hr : risk g w ≤ 0.34 := by
      have hr := (hw.data hg).2.2.1
      split at hr <;> linarith
    by_contra! h
    linarith only [he,hr,hg.short_error h (by linarith)]
  have hh : |x-w| < 4 := by
    by_contra! h
    have h₁ := hw.local_cost hg hs hc (by linarith)
    linarith only [hc,h₁,(hw.remote x).2.2 h]
  obtain ⟨i,rfl⟩ := hk (by rw [abs_le] at hx ⊢; rw [abs_lt] at hh; constructor <;> linarith)
  exact ⟨i,hdw⟩

theorem intervening [Fintype I] (hg : Estimator g) (hx : |x| ≤ 20) (hs : Minimum g x s)
    (hc : cost g x s < 0.48) (hn : ∀ i, Incident Z.z x i → 2 < |s-Z.z i|) :
    0.34 < risk g s := by
  by_contra! h
  obtain ⟨j,hj⟩ := Z.retained hg hx hs hc h
  have far (i : I) (hi : Incident Z.z x i) : 3.6 < |s-Z.z i| := by
    obtain ⟨m,hm⟩ := Z.actual i
    have hr : risk g (Z.z i) ≤ 0.34 := by
      have hr := (hm.data hg).2.2.1
      split at hr <;> linarith
    by_contra! hh
    have ha := wall_near (by linarith [hn i hi] : 1.5 ≤ |s-Z.z i|) hh
    linarith only [ha,pair_le_risk hg (Z.z i) s,hr,h]
  have hsmall := abs_lt.mp (control_small hc)
  rcases le_or_gt (Z.z j) x with h|h
  · obtain ⟨i,hi⟩ := left_exists ⟨j,h⟩
    have hs' := far i (Or.inl hi)
    have hne : i ≠ j := by rintro rfl; linarith
    have hji := hi.2 j h
    have hd := Z.apart i j hne
    rw [abs_of_nonneg (sub_nonneg.mpr hji)] at hd
    have hsi : s < Z.z i := by linarith [abs_lt.mp hj]
    rw [abs_of_neg (sub_neg.mpr hsi)] at hs'
    linarith [hi.1,abs_lt.mp hj]
  · obtain ⟨i,hi⟩ := right_exists ⟨j,h⟩
    have hs' := far i (Or.inr hi)
    have hne : i ≠ j := by rintro rfl; linarith
    have hij := hi.2 j h
    have hd := Z.apart j i hne.symm
    rw [abs_of_nonneg (sub_nonneg.mpr hij)] at hd
    have hsi : Z.z i < s := by linarith [abs_lt.mp hj]
    rw [abs_of_pos (sub_pos.mpr hsi)] at hs'
    linarith [hi.1,abs_lt.mp hj]
#print axioms intervening
end Family
end AppendixB
