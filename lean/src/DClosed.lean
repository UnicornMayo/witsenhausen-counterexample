import BControl

/-! Compactness of the graph with bounded actions and an overlap principle. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set
set_option maxHeartbeats 800000
variable {g : ℝ → ℝ} {a b l L r R : ℝ}

def zone (g : ℝ → ℝ) (a b l L : ℝ) :=
  {x | x ∈ Icc a b ∧ ∃ s ∈ Icc l L, Minimum g x s}

theorem zone_closed (hg : Estimator g) (a b l L : ℝ) : IsClosed (zone g a b l L) := by
  let F : Set (ℝ × ℝ) := ⋂ t : ℝ, {p | cost g p.1 p.2 ≤ cost g p.1 t}
  have hr : Continuous (risk g) := continuous_iff_continuousAt.mpr
    fun y => (hg.risk_diff y).continuousAt
  have hf : IsClosed F := by
    refine isClosed_iInter fun t => isClosed_le ?_ ?_ <;> unfold cost <;> fun_prop
  have he : zone g a b l L = Prod.fst '' ((Icc a b ×ˢ Icc l L) ∩ F) := by
    ext x
    constructor
    · rintro ⟨hx,s,hs,hm⟩
      exact ⟨(x,s),⟨⟨hx,hs⟩,mem_iInter.mpr hm⟩,rfl⟩
    rintro ⟨⟨y,s⟩,⟨⟨hy,hs⟩,hm⟩,rfl⟩
    exact ⟨hy,s,hs,mem_iInter.mp hm⟩
  rw [he]
  exact (((isCompact_Icc.prod isCompact_Icc).inter_right hf).image continuous_fst).isClosed

theorem overlap (hg : Estimator g) (hab : a ≤ b)
    (ha : ∃ s ∈ Icc l L, Minimum g a s) (hb : ∃ s ∈ Icc r R, Minimum g b s)
    (hc : ∀ x ∈ Icc a b, ∀ s, Minimum g x s → s ∈ Icc l L ∨ s ∈ Icc r R) :
    ∃ x ∈ Icc a b, (∃ s ∈ Icc l L, Minimum g x s) ∧ (∃ t ∈ Icc r R, Minimum g x t) := by
  have hu : Icc a b ⊆ zone g a b l L ∪ zone g a b r R := by
    intro x hx
    obtain ⟨s,hs⟩ := minimum_exists hg x
    rcases hc x hx s hs with h|h
    · exact Or.inl ⟨hx,s,h,hs⟩
    exact Or.inr ⟨hx,s,h,hs⟩
  obtain ⟨x,hx,⟨_,hs⟩,_,ht⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    (zone_closed hg a b l L) (zone_closed hg a b r R) hu
    ⟨a,left_mem_Icc.mpr hab,left_mem_Icc.mpr hab,ha⟩
    ⟨b,right_mem_Icc.mpr hab,right_mem_Icc.mpr hab,hb⟩
  exact ⟨x,hx,hs,ht⟩
#print axioms overlap
end AppendixD
