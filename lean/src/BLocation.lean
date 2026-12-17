import ARisk
import Mathlib.Topology.Order.IntermediateValue

/-! Appendix B. The list is its finite set of retained positions. A site
at x belongs to the interval starting at it. -/
noncomputable section
namespace WitsExt.Gap
open Set Real
set_option maxHeartbeats 1200000

def Incident (Z : Finset ℝ) (x z : ℝ) : Prop :=
  z ∈ Z ∧ ((z ≤ x ∧ ∀ u ∈ Z, u ≤ x → u ≤ z) ∨
            (x < z ∧ ∀ u ∈ Z, x < u → z ≤ u))

def SameInterval (Z : Finset ℝ) (x s : ℝ) : Prop := ∀ z ∈ Z, z ≤ x ↔ z ≤ s

variable {a c C d₀ x s z : ℝ} {Z : Finset ℝ} {e : ℝ → ℝ}

lemma left_neighbor (hz : z ∈ Z) (hx : z ≤ x) :
    ∃ u, Incident Z x u ∧ z ≤ u ∧ u ≤ x := by
  let F := Z.filter (· ≤ x)
  have h : z ∈ F := Finset.mem_filter.mpr ⟨hz,hx⟩
  have hn : F.Nonempty := ⟨_,h⟩
  obtain ⟨hu,hu'⟩ := Finset.mem_filter.mp (F.max'_mem hn)
  exact ⟨_,⟨hu,Or.inl ⟨hu',fun v hv hv' => F.le_max' v (Finset.mem_filter.mpr ⟨hv,hv'⟩)⟩⟩,
    F.le_max' z h,hu'⟩

lemma right_neighbor (hz : z ∈ Z) (hx : x < z) :
    ∃ u, Incident Z x u ∧ x < u ∧ u ≤ z := by
  let F := Z.filter (x < ·)
  have h : z ∈ F := Finset.mem_filter.mpr ⟨hz,hx⟩
  have hn : F.Nonempty := ⟨_,h⟩
  obtain ⟨hu,hu'⟩ := Finset.mem_filter.mp (F.min'_mem hn)
  exact ⟨_,⟨hu,Or.inr ⟨hu',fun v hv hv' => F.min'_le v (Finset.mem_filter.mpr ⟨hv,hv'⟩)⟩⟩,
    hu',F.min'_le z h⟩

lemma stay (hmove : |s-x| < d₀) (hfar : ∀ z, Incident Z x z → d₀ < |s-z|) :
    SameInterval Z x s := by
  intro z hz
  constructor
  · intro hx
    obtain ⟨u,hu,hz',hu'⟩ := left_neighbor hz hx
    by_contra! h
    have hf := hfar u hu
    rw [abs_of_neg (by linarith : s-u < 0)] at hf
    linarith [(abs_lt.mp hmove).1]
  · intro hs
    by_contra! h
    obtain ⟨u,hu,hu',hz'⟩ := right_neighbor hz h
    have hf := hfar u hu
    rw [abs_of_nonneg (by linarith : 0 ≤ s-u)] at hf
    linarith [(abs_lt.mp hmove).2]

def Component (e : ℝ → ℝ) (c s : ℝ) := connectedComponentIn {u | e u ≤ c} s

structure Sites (e : ℝ → ℝ) (a c C d₀ : ℝ) (all : Set ℝ) (Z : Finset ℝ) : Prop where
  retained : ∀ z ∈ Z, z ∈ all
  low : ∀ z ∈ all, e z ≤ c
  covers : ∀ u, e u ≤ c → ∃ z ∈ all, z ∈ Component e c u
  diameter : ∀ u, e u ≤ c → ∀ v ∈ Component e c u, |u-v| ≤ d₀
  separated : ∀ u v, e u ≤ c → e v ≤ c → v ∉ Component e c u → √(C/a) ≤ |u-v|

structure Located (e : ℝ → ℝ) (Z : Finset ℝ) (c d₀ x s : ℝ) : Prop where
  high : c < e s
  same : SameInterval Z x s
  far : ∀ z, Incident Z x z → d₀ < |s-z|

def H (a : ℝ) (e : ℝ → ℝ) (x : ℝ) := sInf (range (fun u => a*(u-x)^2 + e u))

lemma bounded_cost (ha : 0 < a) (he : ∀ u, 0 ≤ e u) (x : ℝ) :
    BddBelow (range (fun u => a*(u-x)^2+e u)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨u,rfl⟩
  exact add_nonneg (mul_nonneg ha.le (sq_nonneg _)) (he u)

/-- A presentation using the actual minimum value. The local comparison
is required only at the tested minimizing action. -/
theorem location {all I : Set ℝ} {localCost : ℝ → ℝ → ℝ}
    (ha : 0 < a) (he : ∀ u, 0 ≤ e u) (hd : 0 < d₀) (hgap : C-c ≤ a*d₀^2)
    (hZ : Sites e a c C d₀ all Z)
    (hloc : ∀ z ∈ all, |s-z| ≤ d₀ → min C (localCost z x) ≤ H a e x)
    (hom : ∀ z ∈ all, z ∉ Z → ∀ v ∈ I, C ≤ localCost z v)
    (hx : x ∈ I) (hmin : H a e x = a*(s-x)^2 + e s)
    (hC : H a e x < C) (hi : ∀ z, Incident Z x z → H a e x < localCost z x) :
    Located e Z c d₀ x s := by
  have hf : ∀ z, Incident Z x z → d₀ < |s-z| := by
    intro z hz
    exact lt_of_not_ge fun hv => (lt_min hC (hi z hz)).not_ge (hloc z (hZ.retained z hz.1) hv)
  have hhigh : c < e s := by
    by_contra! hs
    obtain ⟨z,hz,hzs⟩ := hZ.covers s hs
    have hz' : z ∈ Z := by
      by_contra h
      exact hC.not_ge ((le_min le_rfl (hom z hz h x hx)).trans
        (hloc z hz (hZ.diameter s hs _ hzs)))
    have hnear : |s-x| < √(C/a) := by
      apply Real.lt_sqrt_of_sq_lt
      rw [sq_abs,lt_div_iff₀ ha]
      linarith only [he s,hmin,hC]
    obtain ⟨u,hu,hu'⟩ : ∃ u, Incident Z x u ∧ u ∈ uIcc z x := by
      rcases le_or_gt z x with h|h
      · obtain ⟨u,hu,h₁,h₂⟩ := left_neighbor hz' h
        exact ⟨u,hu,mem_uIcc.mpr (.inl ⟨h₁,h₂⟩)⟩
      obtain ⟨u,hu,h₁,h₂⟩ := right_neighbor hz' h
      exact ⟨u,hu,mem_uIcc.mpr (.inr ⟨h₁.le,h₂⟩)⟩
    have hn : u ∉ Component e c s := fun hh => (hf u hu).not_ge (hZ.diameter s hs u hh)
    have hsep := hZ.separated s u hs (hZ.low u (hZ.retained u hu.1)) hn
    have hh : u ∉ uIcc s z := fun h => hn
      (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
        (mem_connectedComponentIn (show s ∈ {u | e u ≤ c} from hs)) hzs h)
    have hdist : |s-u| ≤ |s-x| := by
      rcases mem_uIcc.mp hu' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · have h : s < u := lt_of_not_ge fun h => hh (mem_uIcc.mpr (.inr ⟨h₁,h⟩))
        rw [abs_of_neg (by linarith : s-u < 0)]
        linarith [neg_le_abs (s-x)]
      have h : u < s := lt_of_not_ge fun h => hh (mem_uIcc.mpr (.inl ⟨h,h₂⟩))
      rw [abs_of_pos (by linarith : 0 < s-u)]
      linarith [le_abs_self (s-x)]
    exact hnear.not_ge (hsep.trans hdist)
  have hmove : |s-x| < d₀ := by
    by_contra! hh
    have hb := pow_le_pow_left₀ hd.le hh 2
    rw [sq_abs] at hb
    linarith only [hC,hmin,hhigh,hgap,mul_le_mul_of_nonneg_left hb ha.le]
  exact ⟨hhigh,stay hmove hf,hf⟩
end WitsExt.Gap
