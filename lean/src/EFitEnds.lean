import EFitEndOne

/-! Simultaneous recovery of the two terminal shares by one physical
estimator, without requiring the estimator to be the posterior for the
whole retained interval. -/
noncomputable section
namespace AppendixE.Fit
open Real Set MeasureTheory AppendixA AppendixD AppendixD.Bayes AppendixD.Overlap
set_option maxHeartbeats 3300000
set_option maxRecDepth 7000

variable {S g : ℝ → ℝ} {a b c d : ℝ}

theorem cap_saves (hs : Monotone S) (hg : Estimator g) (h : c < d)
    (x : ℝ) (hx : x ≤ c) :
    cost (capAt S g c d) x (S x) ≤ cost g x (S x) := by
  apply add_le_add_right
  apply integral_mono ((cap_est hs hg h).int_risk _) (hg.int_risk _)
  intro y
  unfold riskAt err capAt
  apply mul_le_mul_of_nonneg_right _ (phi_pos _).le
  rcases _root_.le_total (g (S x+y)) (mean (region c d) S (S x+y)) with hn|hn
  · rw [min_eq_left hn]
  rw [min_eq_right hn]
  apply pow_le_pow_left₀ (sub_nonneg.mpr ((hs hx).trans (end_bounds hs h _).1))
  exact sub_le_sub_right hn _

theorem one_side (hs : Monotone S) (hg : Estimator g) (ha : a ≤ c) (h : c < d) :
    (∫ x in Icc a d, cost (capAt S g c d) x (S x) ∂source) + share S g c d ≤
    (∫ x in Icc a d, cost g x (S x) ∂source) := by
  have hf := cap_est hs hg h
  have hi {f : ℝ → ℝ} (hh : Estimator f) :
      IntegrableOn (fun x => cost f x (S x)) (Ico a c) source :=
    (integrable_cost_on hs hh a c).1.mono_set Ico_subset_Icc_self
  have hd : Disjoint (Ico a c) (Icc c d) := disjoint_left.mpr fun _ hx hx' => hx.2.not_ge hx'.1
  have he := setIntegral_mono_on (hi hf) (hi hg) measurableSet_Ico
    (fun x hx => cap_saves hs hg h x hx.2.le)
  rw [←Ico_union_Icc_eq_Icc ha h.le,
    setIntegral_union hd measurableSet_Icc (hi hf) (integrable_cost_on hs hf c d).1,
    setIntegral_union hd measurableSet_Icc (hi hg) (integrable_cost_on hs hg c d).1,
    add_assoc,(terminal_identity hs hg h).2]
  exact add_le_add_left he _

theorem mono_flip (hs : Monotone S) : Monotone (reflect S) :=
  fun _ _ h => neg_le_neg (hs (neg_le_neg h))

local instance : source.IsNegInvariant := ⟨mirror_source.map_eq⟩
theorem flip_cost_on (S g : ℝ → ℝ) (a d : ℝ) :
    (∫ x in Icc (-d) (-a), cost (reflect g) x (reflect S x) ∂source) =
    (∫ x in Icc a d, cost g x (S x) ∂source) := by
  simp_rw [mirror_cost]
  rw [←integral_indicator measurableSet_Icc,←integral_indicator measurableSet_Icc,
    ← integral_neg_eq_self ((Icc (-d) (-a)).indicator _) source]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have hx : -x ∈ Icc (-d) (-a) ↔ x ∈ Icc a d := by simp only [mem_Icc,neg_le_neg_iff,and_comm]
  by_cases hh : x ∈ Icc a d
  · rw [indicator_of_mem (hx.mpr hh),indicator_of_mem hh,neg_neg]
  rw [indicator_of_notMem (mt hx.mp hh),indicator_of_notMem hh]

theorem preserved_share (hs : Monotone S) (g : ℝ → ℝ) (ha : a < b) (hb : b ≤ c) (hd : c < d) :
    share (reflect S) (reflect (capAt S g c d)) (-b) (-a) =
    share (reflect S) (reflect g) (-b) (-a) := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h₁ := (end_bounds (mono_flip hs) (neg_lt_neg ha) y).1
  simp only [reflect,neg_neg] at h₁
  have h₂ := (end_bounds hs hd (-y)).1
  have h₃ := hs hb
  dsimp only [residue,reflect,capAt]
  rcases _root_.le_total (g (-y)) (mean (region c d) S (-y)) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,max_eq_right (by linarith only [h₁,h₂,h₃]),
    max_eq_right (by linarith only [h₁,h₂,h₃,h])]

def clipEnds (S g : ℝ → ℝ) (a b c d : ℝ) :=
  reflect (capAt (reflect S) (reflect (capAt S g c d)) (-b) (-a))

theorem clipEnds_est (hs : Monotone S) (hg : Estimator g) (ha : a < b) (hd : c < d) :
    Estimator (clipEnds S g a b c d) :=
  reflect_estimator (cap_est (mono_flip hs) (reflect_estimator (cap_est hs hg hd)) (neg_lt_neg ha))

theorem recovered (hs : Monotone S) (hg : Estimator g) (ha : a < b) (hb : b ≤ c) (hd : c < d) :
    (∫ x in Icc a d, cost (clipEnds S g a b c d) x (S x) ∂source) +
      share (reflect S) (reflect g) (-b) (-a) + share S g c d ≤
    (∫ x in Icc a d, cost g x (S x) ∂source) := by
  have hi := one_side hs hg (ha.le.trans hb) hd
  have hj := one_side (mono_flip hs) (reflect_estimator (cap_est hs hg hd))
    (neg_le_neg (hb.trans hd.le)) (neg_lt_neg ha)
  rw [←flip_cost_on S (clipEnds S g a b c d) a d,clipEnds,reflect_twice,
    ←preserved_share hs g ha hb hd]
  rw [flip_cost_on] at hj
  exact (add_le_add_left hj _).trans hi

theorem two_ends (hs : Monotone S) (hg : Estimator g) (ha : a < b) (hb : b ≤ c) (hd : c < d) :
    ∃ f : ℝ → ℝ, Estimator f ∧
    (∫ x in Icc a d, cost f x (S x) ∂source) +
      share (reflect S) (reflect g) (-b) (-a) + share S g c d ≤
    (∫ x in Icc a d, cost g x (S x) ∂source) :=
  ⟨_,clipEnds_est hs hg ha hd,recovered hs hg ha hb hd⟩

#print axioms recovered
#print axioms two_ends
end AppendixE.Fit
