import Witsenhausen.Bellman.Risk

/-!
# The two-target frontier for arbitrary integrable densities

Only the common support calls for a tradeoff. On each part seen by just one
density, use that target at every parameter, including both endpoints. This
choice makes each risk continuous even for disjoint observation masks.
-/
noncomputable section
open MeasureTheory Set
namespace Bellman

structure FrontierFamily (ℓ ℓ' : ℝ → ℝ) (u v : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  valid : ∀ t ∈ Icc (0 : ℝ) 1, RiskOK (F t) ℓ u ∧ RiskOK (F t) ℓ' v
  left_cont : ContinuousOn (fun t => risk (F t) ℓ u) (Icc 0 1)
  right_cont : ContinuousOn (fun t => risk (F t) ℓ' v) (Icc 0 1)
  left_zero : risk (F 0) ℓ u = 0
  right_zero : risk (F 1) ℓ' v = 0
  weighted : ∀ t ∈ Icc (0 : ℝ) 1, binaryPrice ℓ ℓ' u v (1-t) t =
    (1-t) * risk (F t) ℓ u + t * risk (F t) ℓ' v

def frontierEstimator (ℓ ℓ' : ℝ → ℝ) (u v t y : ℝ) : ℝ :=
  if ℓ y = 0 then v else if ℓ' y = 0 then u else binaryEstimator ℓ ℓ' u v (1-t) t y

variable {ℓ ℓ' : ℝ → ℝ} {u v t : ℝ}

private theorem frontier_denom {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc 0 1) :
    0 < (1-t)*a + t*b := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h, ha]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos h hb)

private theorem frontier_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b)
    (u v : ℝ) : ((a*u+b*v)/(a+b)-u)^2 ≤ (v-u)^2 := by
  have h : (a*u+b*v)/(a+b)-u = b/(a+b)*(v-u) := by field_simp; ring
  rw [h, sq_le_sq, abs_mul, abs_of_nonneg (div_nonneg hb hab.le)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hab).mpr (le_add_of_nonneg_left ha))

private theorem frontier_bounds (hl0 : ∀ y, 0 ≤ ℓ y) (hr0 : ∀ y, 0 ≤ ℓ' y)
    (u v : ℝ) (ht : t ∈ Icc 0 1) (y : ℝ) :
    (frontierEstimator ℓ ℓ' u v t y - u)^2 ≤ (v-u)^2 ∧
    (frontierEstimator ℓ ℓ' u v t y - v)^2 ≤ (v-u)^2 := by
  by_cases h : ℓ y = 0
  · simp [frontierEstimator, h, sq_nonneg]
  by_cases h' : ℓ' y = 0
  · simp [frontierEstimator, h, h', sq_nonneg, show (u-v)^2 = (v-u)^2 by ring]
  have a := mul_nonneg (sub_nonneg.mpr ht.2) (hl0 y)
  have b := mul_nonneg ht.1 (hr0 y)
  have ab := frontier_denom ((hl0 y).lt_of_ne (Ne.symm h)) ((hr0 y).lt_of_ne (Ne.symm h')) ht
  simp only [frontierEstimator, ite_eq_right h, ite_eq_right h', binaryEstimator]
  refine ⟨frontier_sq a b ab u v, ?_⟩
  rw [add_comm ((1-t)*ℓ y*u), add_comm ((1-t)*ℓ y), show (v-u)^2 = (u-v)^2 by ring]
  exact frontier_sq b a (ab.trans_eq (add_comm _ _)) v u

private theorem frontier_cont (hl0 : ∀ y, 0 ≤ ℓ y) (hr0 : ∀ y, 0 ≤ ℓ' y)
    (u v y : ℝ) : ContinuousOn (fun t => frontierEstimator ℓ ℓ' u v t y) (Icc 0 1) := by
  by_cases h : ℓ y = 0
  · simp only [frontierEstimator, ite_eq_left h]
    exact continuousOn_const
  by_cases h' : ℓ' y = 0
  · simp only [frontierEstimator, ite_eq_right h, ite_eq_left h']
    exact continuousOn_const
  simp only [frontierEstimator, ite_eq_right h, ite_eq_right h', binaryEstimator]
  have ha : ContinuousOn (fun t : ℝ => (1-t)*ℓ y) (Icc 0 1) := by fun_prop
  have hb : ContinuousOn (fun t : ℝ => t*ℓ' y) (Icc 0 1) := by fun_prop
  exact ((ha.mul continuousOn_const).add (hb.mul continuousOn_const)).div (ha.add hb)
    fun _ ht => (frontier_denom ((hl0 y).lt_of_ne (Ne.symm h))
      ((hr0 y).lt_of_ne (Ne.symm h')) ht).ne'

private theorem frontier_side {F : ℝ → ℝ → ℝ} {D z : ℝ}
    (hm : ∀ t, Measurable (F t)) (hc : ∀ y, ContinuousOn (fun t => F t y) (Icc 0 1))
    (hl : Measurable ℓ) (hl0 : ∀ y, 0 ≤ ℓ y) (il : Integrable ℓ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, (F t y-z)^2 ≤ D) :
    (∀ t ∈ Icc (0 : ℝ) 1, RiskOK (F t) ℓ z) ∧
    ContinuousOn (fun t => risk (F t) ℓ z) (Icc 0 1) := by
  have hm' (t : ℝ) : AEStronglyMeasurable (fun y => (F t y-z)^2 * ℓ y) :=
    ((((hm t).sub measurable_const).pow_const (2 : ℕ)).mul hl).aestronglyMeasurable
  have hbound (t : ℝ) (ht : t ∈ Icc 0 1) : ∀ᵐ y, ‖(F t y-z)^2 * ℓ y‖ ≤ D * ℓ y := by
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hl0 y))]
    exact mul_le_mul_of_nonneg_right (hb t ht y) (hl0 y)
  refine ⟨fun t ht => ⟨hm t, hl, hl0, (il.const_mul D).mono' (hm' t) (hbound t ht)⟩, ?_⟩
  exact continuousOn_of_dominated (F := fun t y => (F t y - z)^2 * ℓ y)
    (fun t _ => hm' t) hbound (il.const_mul D)
    (.of_forall fun y => (((hc y).sub continuousOn_const).pow 2).mul continuousOn_const)

theorem frontier_family (hl : Measurable ℓ) (hr : Measurable ℓ')
    (hl0 : ∀ y, 0 ≤ ℓ y) (hr0 : ∀ y, 0 ≤ ℓ' y) (il : Integrable ℓ) (ir : Integrable ℓ')
    (u v : ℝ) : FrontierFamily ℓ ℓ' u v (frontierEstimator ℓ ℓ' u v) := by
  have hm (t : ℝ) : Measurable (frontierEstimator ℓ ℓ' u v t) :=
    Measurable.ite (measurableSet_eq_fun hl measurable_const) measurable_const
      (Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const
        (measurable_binaryEstimator hl hr u v (1-t) t))
  have hc := frontier_cont hl0 hr0 u v
  obtain ⟨hL, hLc⟩ := frontier_side hm hc hl hl0 il
    (fun _ ht y => (frontier_bounds hl0 hr0 u v ht y).1)
  obtain ⟨hR, hRc⟩ := frontier_side hm hc hr hr0 ir
    (fun _ ht y => (frontier_bounds hl0 hr0 u v ht y).2)
  refine ⟨fun t ht => ⟨hL t ht, hR t ht⟩, hLc, hRc, ?_, ?_, ?_⟩
  · have hz (y : ℝ) : (frontierEstimator ℓ ℓ' u v 0 y - u)^2 * ℓ y = 0 := by
      by_cases h : ℓ y = 0
      · simp [h]
      simp [frontierEstimator, binaryEstimator, h, mul_div_cancel_left₀ _ h]
    simp [risk, hz]
  · have hz (y : ℝ) : (frontierEstimator ℓ ℓ' u v 1 y - v)^2 * ℓ' y = 0 := by
      by_cases h : ℓ' y = 0
      · simp [h]
      simp [frontierEstimator, binaryEstimator, h, mul_div_cancel_left₀ _ h]
    simp [risk, hz]
  · intro t ht
    rw [← binaryCost_eq (hL t ht) (hR t ht), binaryPrice, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : ℓ y = 0
    · simp [binaryCost, frontierEstimator, h]
    by_cases h' : ℓ' y = 0
    · simp [binaryCost, frontierEstimator, h, h']
    have hmin := (binaryCost_minimum hl0 hr0 (sub_nonneg.mpr ht.2) ht.1 id u v y).1
    simpa only [binaryCost, frontierEstimator, ite_eq_right h, ite_eq_right h'] using hmin.symm

variable {F : ℝ → ℝ → ℝ}

/-- When the competitor has zero left risk, the weighted comparison bounds
the right risk at every positive parameter. Continuity includes t = 0. -/
theorem FrontierFamily.zero_le (h : FrontierFamily ℓ ℓ' u v F)
    {f : ℝ → ℝ} (hf : RiskOK f ℓ u) (hf' : RiskOK f ℓ' v)
    (hz : risk f ℓ u ≤ 0) : risk (F 0) ℓ' v ≤ risk f ℓ' v := by
  have hcl : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp hcl
  apply le_of_tendsto ((h.right_cont 0 ⟨le_rfl, zero_le_one⟩).mono Ioc_subset_Icc_self)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have h0 := sub_nonneg.mpr ht.2
  have hcost := binaryPrice_le_risk hf hf' h0 ht.1.le
  rw [h.weighted t ht'] at hcost
  apply le_of_mul_le_mul_left _ ht.1
  exact le_of_add_le_add_left (hcost.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hz.trans (risk_nonneg (h.valid t ht').1)) h0) le_rfl))

theorem FrontierFamily.exists_min (h : FrontierFamily ℓ ℓ' u v F) (r : ℝ) (hrb : 0 ≤ r) :
    ∃ z, IsLeast {t | ∃ f, RiskOK f ℓ u ∧ RiskOK f ℓ' v ∧
      risk f ℓ u ≤ r ∧ risk f ℓ' v = t} z := by
  by_cases hfull : risk (F 1) ℓ u ≤ r
  · obtain ⟨h₁,h₂⟩ := h.valid 1 ⟨zero_le_one,le_rfl⟩
    refine ⟨0, ⟨F 1, h₁, h₂, hfull, h.right_zero⟩, ?_⟩
    rintro _ ⟨f, _, hf', _, rfl⟩
    exact risk_nonneg hf'
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc zero_le_one h.left_cont
    (show r ∈ Icc (risk (F 0) ℓ u) (risk (F 1) ℓ u) from
      ⟨h.left_zero.trans_le hrb, (lt_of_not_ge hfull).le⟩)
  obtain ⟨h₁,h₂⟩ := h.valid t ht
  refine ⟨risk (F t) ℓ' v, ⟨F t, h₁, h₂, heq.le, rfl⟩, ?_⟩
  rintro _ ⟨f, hf, hf', hb, rfl⟩
  change risk (F t) ℓ u = r at heq
  rcases ht.1.eq_or_lt with ht0 | ht0
  · subst t
    exact h.zero_le hf hf' (hb.trans (heq.symm.trans h.left_zero).le)
  have h0 := sub_nonneg.mpr ht.2
  have hcost := binaryPrice_le_risk hf hf' h0 ht0.le
  rw [h.weighted t ht, heq] at hcost
  exact le_of_mul_le_mul_left (le_of_add_le_add_left
    (hcost.trans (add_le_add (mul_le_mul_of_nonneg_left hb h0) le_rfl))) ht0

theorem frontier_exists (hl : Measurable ℓ) (hr : Measurable ℓ')
    (hl0 : ∀ y, 0 ≤ ℓ y) (hr0 : ∀ y, 0 ≤ ℓ' y) (il : Integrable ℓ) (ir : Integrable ℓ')
    (u v r : ℝ) (hrb : 0 ≤ r) :
    ∃ z, IsLeast {t | ∃ f, RiskOK f ℓ u ∧ RiskOK f ℓ' v ∧
      risk f ℓ u ≤ r ∧ risk f ℓ' v = t} z :=
  (frontier_family hl hr hl0 hr0 il ir u v).exists_min r hrb

end Bellman
