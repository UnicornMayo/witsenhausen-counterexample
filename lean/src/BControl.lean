import BGeometry

/-! Actual Bellman value and incident-site alternatives. -/
noncomputable section
namespace AppendixB
open AppendixA Set
set_option maxHeartbeats 1400000
variable {g : ℝ → ℝ} {s x : ℝ} {I : Type*}

def H (g : ℝ → ℝ) (x : ℝ) := sInf (range (cost g x))

theorem minimum_exists (hg : Estimator g) (x : ℝ) : ∃ s, Minimum g x s := by
  have hr : Continuous (risk g) := continuous_iff_continuousAt.mpr
    fun y => (hg.risk_diff y).continuousAt
  have hc : Continuous (cost g x) := by unfold cost; fun_prop
  let d := 1+25*risk g x
  have hd : 0 < d := by unfold d; linarith [risk_nonneg g x]
  have hx : x ∈ Icc (x-d) (x+d) := ⟨by linarith,by linarith⟩
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn ⟨x,hx⟩ hc.continuousOn
  refine ⟨s,fun v => ?_⟩
  by_cases h : v ∈ Icc (x-d) (x+d)
  · exact hs h
  refine (hs hx).trans ?_
  have hv : d < |v-x| := by
    by_contra! hh
    exact h ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩
  have hsq := pow_le_pow_left₀ hd.le hv.le 2
  rw [sq_abs] at hsq
  unfold d at hsq
  unfold cost
  linarith only [hsq,risk_nonneg g v,sq_nonneg (risk g x),risk_nonneg g x]

theorem value_eq (h : Minimum g x s) : H g x = cost g x s :=
  IsLeast.csInf_eq ⟨mem_range_self s,by rintro _ ⟨v,rfl⟩; exact h v⟩

theorem value_le (hg : Estimator g) (x v : ℝ) : H g x ≤ cost g x v := by
  obtain ⟨s,h⟩ := minimum_exists hg x
  rw [value_eq h]
  exact h v

theorem value_concave (hg : Estimator g) :
    ConcaveOn ℝ univ (fun x => H g x - (1/25)*x^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb h
  simp only [smul_eq_mul]
  obtain ⟨s,hs⟩ := minimum_exists hg (a*x+b*y)
  rw [value_eq hs]
  have h₁ := mul_le_mul_of_nonneg_left (value_le hg x s) ha
  have h₂ := mul_le_mul_of_nonneg_left (value_le hg y s) hb
  unfold cost at *
  linarith only [h₁,h₂,congrArg (fun k => k*((1/25)*(s^2)+risk g s)) h]

theorem value_continuous (hg : Estimator g) : Continuous (H g) := by
  have hh := continuousOn_univ.mp ((value_concave hg).continuousOn isOpen_univ)
  simpa only [Pi.add_def,sub_add_cancel] using hh.add (show Continuous (fun x : ℝ => (1/25)*x^2) by fun_prop)

namespace Family
variable (Z : Family g I)

def R (i : I) := reach (Z.A i) (Z.ξ i)

theorem members (hg : Estimator g) (i : I) :
    0 ≤ Z.ξ i ∧ Z.ξ i ≤ 0.34 ∧
    (Z.A i = true → Z.ξ i ≤ 0.12) ∧ (Z.A i = false → 0.11 < Z.ξ i) ∧
    Z.ξ i = (if Z.A i then mark g (Z.z i) else risk g (Z.z i)) := by
  obtain ⟨m,hm⟩ := Z.actual i
  obtain ⟨h₁,h₂,h₃,_⟩ := hm.data hg
  rcases h : Z.A i with _|_ <;> simp only [Site,h,Bool.false_eq_true,↓reduceIte] at hm h₃ ⊢
  · obtain ⟨_,hl,_,he,he'⟩ := hm
    exact ⟨h₁,h₂.trans h₃,by simp,fun _ => by linarith,by rw [he,he']⟩
  · exact ⟨h₁,by linarith,fun _ => h₂.trans h₃,by simp,hm.2.2.2.2.2.2.2.1⟩

theorem radii (hg : Estimator g) (i : I) : 3.62 ≤ Z.R i ∧ Z.R i ≤ 5 :=
  reach_bounds (Z.members hg i).2.1

theorem wall (hg : Estimator g) (i : I) (hd : 2 ≤ |s-Z.z i|) (hc : cost g x s < 0.48) :
    0.34+0.36*(Z.R i-|s-Z.z i|) ≤ risk (project s (Z.z i) g) s := by
  obtain ⟨m,hm⟩ := Z.actual i
  exact project_wall hg (hm.data hg).2.2.1 (Z.members hg i).2.2.2.2 hd (risk_small hc)

structure Between (x s : ℝ) : Prop where
  low : cost g x s < 0.48
  high : 0.34 < risk g s
  same : ∀ i, Z.z i ≤ x ↔ Z.z i ≤ s
  far : ∀ i, Incident Z.z x i → 2 < |s-Z.z i|
  projected : ∀ i, Incident Z.z x i → 0.34+0.36*(Z.R i-|s-Z.z i|) ≤
    risk (project s (Z.z i) g) s

theorem alternatives [Fintype I] (hg : Estimator g) (hx : |x| ≤ 20)
    (hs : Minimum g x s) (hc : cost g x s < 0.48) :
    (∃ i, Incident Z.z x i ∧ price (Z.A i) (Z.z i) (Z.ξ i) x ≤ cost g x s) ∨
      Z.Between x s := by
  by_cases h : ∃ i, Incident Z.z x i ∧ |s-Z.z i| ≤ 2
  · obtain ⟨i,hi,hd⟩ := h
    obtain ⟨m,hm⟩ := Z.actual i
    exact Or.inl ⟨i,hi,hm.local_cost hg hs hc hd⟩
  push Not at h
  have he := Z.intervening hg hx hs hc h
  have close := abs_lt.mp (control_close hc he.le).2
  refine Or.inr ⟨hc,he,?_,h,fun i hi => Z.wall hg i (h i hi).le hc⟩
  intro i
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := left_exists ⟨i,hi⟩
    have hd := h j (Or.inl hj)
    by_contra! ht
    have hs' : s < Z.z j := ht.trans_le (hj.2 i hi)
    rw [abs_of_neg (sub_neg.mpr hs')] at hd
    linarith [hj.1]
  · intro hi
    by_contra! ht
    obtain ⟨j,hj⟩ := right_exists ⟨i,ht⟩
    have hd := h j (Or.inr hj)
    rw [abs_of_nonneg (sub_nonneg.mpr ((hj.2 i ht).trans hi))] at hd
    linarith [hj.1]

theorem bellman [Fintype I] (hg : Estimator g) (hx : |x| ≤ 20) (hc : H g x < 0.48) :
    (∃ i, Incident Z.z x i ∧ price (Z.A i) (Z.z i) (Z.ξ i) x ≤ H g x) ∨
      ∃ s, Minimum g x s ∧ Z.Between x s := by
  obtain ⟨s,hs⟩ := minimum_exists hg x
  rw [value_eq hs] at hc ⊢
  exact (Z.alternatives hg hx hs hc).imp_right fun h => ⟨s,hs,h⟩
#print axioms bellman
#print axioms value_continuous
end Family
end AppendixB
