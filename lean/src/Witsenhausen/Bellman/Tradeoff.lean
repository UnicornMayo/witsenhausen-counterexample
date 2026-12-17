import Witsenhausen.Bellman.Budget
import Witsenhausen.Bellman.Frontier

/-!
# Two-site duality and risk budgets

Equation (4.2) for the constant targets in §4.3. No compactness assumption
on a class of estimators is needed. Scalar multipliers need not attain the
supremum when the first target has no error budget.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Bellman

variable {ℓ ℓ' : ℝ → ℝ} {u v r a b : ℝ} {F : ℝ → ℝ → ℝ}

def available (ℓ ℓ' : ℝ → ℝ) (u v r : ℝ) : Set ℝ :=
  {t | ∃ f, RiskOK f ℓ u ∧ RiskOK f ℓ' v ∧ risk f ℓ u ≤ r ∧ risk f ℓ' v = t}

def tradeoff (ℓ ℓ' : ℝ → ℝ) (u v r : ℝ) : ℝ := sInf (available ℓ ℓ' u v r)

/-- Scaling works even where the denominator vanishes. -/
theorem binaryPrice_scale (ℓ ℓ' : ℝ → ℝ) (u v a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    binaryPrice ℓ ℓ' u v (c*a) (c*b) = c * binaryPrice ℓ ℓ' u v a b := by
  have scale (x y : ℝ) : (c*x)*(c*y)/(c*x+c*y) = c*(x*y/(x+y)) := by
    rw [← mul_add, show c*x*(c*y) = c*(c*(x*y)) by ring, mul_div_mul_left _ _ hc, mul_div_assoc]
  unfold binaryPrice
  rw [mul_left_comm c]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simpa only [mul_assoc] using scale (a * ℓ y) (b * ℓ' y)

theorem FrontierFamily.least (h : FrontierFamily ℓ ℓ' u v F) (hr : 0 ≤ r) :
    IsLeast (available ℓ ℓ' u v r) (tradeoff ℓ ℓ' u v r) := by
  obtain ⟨z, hz⟩ : ∃ z, IsLeast (available ℓ ℓ' u v r) z := h.exists_min r hr
  rwa [tradeoff, hz.csInf_eq]

/-- A normalized supporting line, with right multiplier one. -/
theorem FrontierFamily.support (h : FrontierFamily ℓ ℓ' u v F) {t : ℝ}
    (ht : t ∈ Ioc 0 1) :
    binaryPrice ℓ ℓ' u v ((1-t)/t) 1 = ((1-t)/t) * risk (F t) ℓ u + risk (F t) ℓ' v := by
  apply mul_left_cancel₀ ht.1.ne'
  rw [← binaryPrice_scale _ _ _ _ _ _ ht.1.ne', mul_div_cancel₀ _ ht.1.ne', mul_one,
    h.weighted _ ⟨ht.1.le, ht.2⟩, mul_add, ← mul_assoc, mul_div_cancel₀ _ ht.1.ne']

/-- The first identity of (4.2). For zero budget the supporting parameters
can escape to infinity. Pass to the limit in the *right risk*, which
remains continuous on the closed parameter interval. -/
theorem FrontierFamily.dual (h : FrontierFamily ℓ ℓ' u v F) (hr : 0 ≤ r) :
    IsLUB {x | ∃ s : ℝ, 0 ≤ s ∧ x = binaryPrice ℓ ℓ' u v s 1 - s*r}
      (tradeoff ℓ ℓ' u v r) := by
  have hmin := h.least hr
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · rintro x ⟨s, hs, rfl⟩
    obtain ⟨f, hu, hv, hbudget, hval⟩ := hmin.1
    have hp := binaryPrice_le_risk hu hv hs zero_le_one
    rw [one_mul, hval] at hp
    linarith only [hp, mul_le_mul_of_nonneg_left hbudget hs]
  · intro M hM
    have support (t : ℝ) (ht : t ∈ Ioc 0 1) (hr' : r ≤ risk (F t) ℓ u) :
        risk (F t) ℓ' v ≤ M := by
      have hs := div_nonneg (sub_nonneg.mpr ht.2) ht.1.le
      have hm := hM ⟨(1-t)/t, hs, rfl⟩
      rw [h.support ht] at hm
      linarith only [hm, mul_le_mul_of_nonneg_left hr' hs]
    have feasible (t : ℝ) (ht : t ∈ Icc 0 1) (hb : risk (F t) ℓ u ≤ r) :
        tradeoff ℓ ℓ' u v r ≤ risk (F t) ℓ' v :=
      hmin.2 ⟨F t, (h.valid t ht).1, (h.valid t ht).2, hb, rfl⟩
    rcases le_total (risk (F 1) ℓ u) r with hr1 | hr1
    · apply (feasible 1 h1 hr1).trans
      have hm := hM ⟨0, le_rfl, rfl⟩
      have hw := h.weighted 1 h1
      simp only [sub_self, zero_mul, one_mul, zero_add] at hw
      rwa [zero_mul, sub_zero, hw] at hm
    rcases hr.eq_or_lt with hzero | hpos
    · apply (feasible 0 h0 (h.left_zero.trans hzero).le).trans
      have hc := (h.right_cont.continuousWithinAt h0).mono Ioc_subset_Icc_self
      have := left_nhdsWithin_Ioc_neBot (show (0:ℝ) < 1 from zero_lt_one)
      apply le_of_tendsto hc.tendsto
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact support t ht (hzero.ge.trans (risk_nonneg (h.valid t ⟨ht.1.le, ht.2⟩).1))
    · obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc zero_le_one h.left_cont
        (show r ∈ Icc (risk (F 0) ℓ u) (risk (F 1) ℓ u) from ⟨h.left_zero.le.trans hr, hr1⟩)
      have hpos' : 0 < t := ht.1.lt_of_ne fun heq => by
        subst t
        exact hpos.ne (h.left_zero.symm.trans ht')
      exact (feasible t ht ht'.le).trans (support t ⟨hpos', ht.2⟩ ht'.ge)

/-- Every nonnegative pair of weights has a minimizing estimator with
both *individual* risks finite, even for weights on the coordinate axes. -/
theorem FrontierFamily.realizes (h : FrontierFamily ℓ ℓ' u v F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ f, RiskOK f ℓ u ∧ RiskOK f ℓ' v ∧
      binaryPrice ℓ ℓ' u v a b = a * risk f ℓ u + b * risk f ℓ' v := by
  rcases (add_nonneg ha hb).eq_or_lt with he | hp
  · obtain ⟨hu, hv⟩ := h.valid 0 ⟨le_rfl, zero_le_one⟩
    refine ⟨F 0, hu, hv, ?_⟩
    have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [binaryPrice, ha', hb']
  let t := b / (a+b)
  have ht : t ∈ Icc 0 1 := ⟨div_nonneg hb hp.le,
    (div_le_one hp).mpr (le_add_of_nonneg_left ha)⟩
  obtain ⟨hu, hv⟩ := h.valid t ht
  refine ⟨F t, hu, hv, ?_⟩
  have ht' : (a+b) * t = b := mul_div_cancel₀ _ hp.ne'
  have hs : (a+b) * (1-t) = a := by rw [mul_sub, ht']; ring
  have he := binaryPrice_scale ℓ ℓ' u v (1-t) t hp.ne'
  rw [hs, ht', h.weighted _ ht, mul_add, ← mul_assoc, hs, ← mul_assoc, ht'] at he
  exact he

/-- Second identity of (4.2), with a minimum for finite densities. -/
theorem FrontierFamily.recover (h : FrontierFamily ℓ ℓ' u v F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsLeast {x | ∃ r, 0 ≤ r ∧ x = a*r + b*tradeoff ℓ ℓ' u v r}
      (binaryPrice ℓ ℓ' u v a b) := by
  have low (r : ℝ) (hr : 0 ≤ r) :
      binaryPrice ℓ ℓ' u v a b ≤ a*r + b*tradeoff ℓ ℓ' u v r := by
    obtain ⟨f, hu, hv, hc, he⟩ := (h.least hr).1
    rw [← he]
    exact (binaryPrice_le_risk hu hv ha hb).trans
      (add_le_add (mul_le_mul_of_nonneg_left hc ha) le_rfl)
  constructor
  · obtain ⟨f, hu, hv, he⟩ := h.realizes ha hb
    have h0 := risk_nonneg hu
    have ht := (h.least h0).2 (show risk f ℓ' v ∈ available ℓ ℓ' u v (risk f ℓ u) from
      ⟨f, hu, hv, le_rfl, rfl⟩)
    refine ⟨_, h0, le_antisymm (low _ h0) ?_⟩
    rw [he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hb)
  · rintro _ ⟨r, hr, rfl⟩
    exact low r hr

/-- Both identities with explicit supremum and infimum. The targets
are real constants as needed for the sites in Theorem 4.7. -/
theorem error_budget (hl : Measurable ℓ) (hr : Measurable ℓ')
    (hl0 : ∀ y, 0 ≤ ℓ y) (hr0 : ∀ y, 0 ≤ ℓ' y) (il : Integrable ℓ) (ir : Integrable ℓ')
    (u v : ℝ) (hrb : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsLeast (available ℓ ℓ' u v r) (tradeoff ℓ ℓ' u v r) ∧
    tradeoff ℓ ℓ' u v r = sSup {x | ∃ s : ℝ, 0 ≤ s ∧ x = binaryPrice ℓ ℓ' u v s 1 - s*r} ∧
    binaryPrice ℓ ℓ' u v a b = sInf {x | ∃ t, 0 ≤ t ∧ x = a*t + b*tradeoff ℓ ℓ' u v t} := by
  have h := frontier_family hl hr hl0 hr0 il ir u v
  exact ⟨h.least hrb, ((h.dual hrb).csSup_eq ⟨_, 0, le_rfl, rfl⟩).symm,
    (h.recover ha hb).csInf_eq.symm⟩

namespace Sites
variable {V : Type*} {μ : Measure ℝ} (D : Sites V μ)

def T (u v : V) (r : ℝ) := tradeoff (D.ℓ u) (D.ℓ v) (D.z u) (D.z v) r

theorem gaussian_mask (hnoise : D.law = normalAt) (u : V) :
    Measurable (D.ℓ u) ∧ (∀ y, 0 ≤ D.ℓ u y) ∧ Integrable (D.ℓ u) := by
  unfold ℓ
  rw [hnoise]
  have h := (D.measurable u).mul (measurable_gaussianPDFReal (D.z u) 1)
  have hn := fun y => mul_nonneg (D.mask u y).1 (gaussianPDFReal_nonneg (D.z u) 1 y)
  refine ⟨h, hn, (integrable_gaussianPDFReal (D.z u) 1).mono_nonneg
    h.aestronglyMeasurable (.of_forall hn) ?_⟩
  exact .of_forall fun y => mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _) (D.mask u y).2

/-- Discharge the two-target hypothesis used in the budget recursion
for the paper's Gaussian observation masks, including disjoint supports. -/
theorem gaussian_pair_minimum (hnoise : D.law = normalAt) : D.PairMinimum D.T := by
  intro u v _ r hr
  obtain ⟨hu, hu0, iu⟩ := D.gaussian_mask hnoise u
  obtain ⟨hv, hv0, iv⟩ := D.gaussian_mask hnoise v
  exact (frontier_family hu hv hu0 hv0 iu iv (D.z u) (D.z v)).least hr

/-- Equation (4.13), with no two-target oracle assumption. -/
theorem gaussian_budget (hnoise : D.law = normalAt) {u : V} {us : List V}
    (path : (u :: us).IsChain D.link) :
    D.Separate u us (D.ξ u) ↔ ∃ b, D.remaining D.T u us (D.ξ u) = some b ∧ 0 ≤ b :=
  (D.gaussian_pair_minimum hnoise).separate_iff path

end Sites
end Bellman
