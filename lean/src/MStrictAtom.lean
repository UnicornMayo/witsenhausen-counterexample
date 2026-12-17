import MStrictEnergy
import MStrictKernelDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Point masses in the extended rank space of Theorem 3.3. The
generalized inverse takes the value u throughout a jump interval,
up to its lower endpoint. Endpoints also cover zero-size jumps. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set Function MainPaper.Carry
set_option maxHeartbeats 1400000

def spike (u : ℝ) : ℝ → ℝ := ({u} : Set ℝ).indicator (fun _ => 1)

variable {Q T : ℝ → ℝ} {a u α β : ℝ}
namespace Regular
variable (b : Regular Q T a)
include b

theorem spike_mem (hu : u ∈ U) : MemLp (spike u) 2 (rankMeasure a Q T) :=
  memLp_indicator_const 2 (measurableSet_singleton u) 1
    (Or.inr (b.finite isCompact_singleton (singleton_subset_iff.mpr hu)))

theorem atom (hu : u ∈ U) :
    (rankMeasure a Q T).real {u} = a * deriv Q u * (T u - leftLim T u) := by
  rw [Measure.real, rankMeasure, withDensity_apply _ (measurableSet_singleton u),
    lintegral_singleton, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_pos b.pos (b.smooth u hu).2).le,
    atom_raw b.ordered b.right hu,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (left_le b.ordered hu))]

theorem fiber (hu : u ∈ U) :
    ∀ᵐ s ∂volume, r T s = u ↔ s ∈ Ioc (leftLim T u) (T u) := by
  have hl := left_lub b.ordered hu
  filter_upwards [(countable_singleton (leftLim T u)).ae_notMem volume] with s hs
  constructor
  · intro he
    have hh : leftLim T u ≤ s := by
      apply hl.2
      rintro _ ⟨v,hv,rfl⟩
      have hvU : v ∈ U := ⟨hv.1,hv.2.trans hu.2⟩
      by_contra! hvs
      exact hv.2.not_ge (he.ge.trans ((r_le b.ordered b.right hvU).mpr hvs.le))
    exact ⟨hh.lt_of_ne (Ne.symm hs), (r_le b.ordered b.right hu).mp he.le⟩
  intro h
  apply le_antisymm ((r_le b.ordered b.right hu).mpr h.2)
  by_contra! hsu
  obtain ⟨v,hv,hvu⟩ := exists_between hsu
  have hv₀ : 0 < v := (r_nonneg T s).trans_lt hv
  have hvU : v ∈ U := ⟨hv₀,hvu.trans hu.2⟩
  exact h.1.not_ge (((r_le b.ordered b.right hvU).mp hv.le).trans
      (hl.1 ⟨v,⟨hv₀,hvu⟩,rfl⟩))

theorem spike_integral (ha : α ∈ U) (hb : β ∈ U) (hu : u ∈ Ioo α β) (F : ℝ → ℝ) :
    (∫ s in Ioc (T α) (T β), spike u (r T s) * F s) =
      ∫ s in Ioc (leftLim T u) (T u), F s := by
  have hx : u ∈ U := ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
  have hsub : Ioc (leftLim T u) (T u) ⊆ Ioc (T α) (T β) :=
    Ioc_subset_Ioc ((left_lub b.ordered hx).1 ⟨α,⟨ha.1,hu.1⟩,rfl⟩)
      (b.ordered hx hb hu.2.le)
  trans ∫ s in Ioc (T α) (T β), (Ioc (leftLim T u) (T u)).indicator F s
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (b.fiber hx)] with s hs
    by_cases hr : r T s = u
    · simp [spike, indicator_of_mem (hs.mp hr), hr]
    simp [spike, indicator_of_notMem (mt hs.mpr hr), hr]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub]

theorem spike_eval (ha : α ∈ U) (hb : β ∈ U) (hu : u ∈ Ioo α β) (g : Hilb (R.map T)) :
    -(∫ s in Ioc (T α) (T β), spike u (r T s) * inner ℝ g (kernel' (law_ne b.signal) s)) =
      inner ℝ g (kernel (law_ne b.signal) (leftLim T u) - kernel (law_ne b.signal) (T u)) := by
  have hx : u ∈ U := ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
  have hc : Continuous (fun s => inner ℝ g (kernel' (law_ne b.signal) s)) :=
    continuous_const.inner (kernel'_continuous (law_ne b.signal))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => inner_kernel_deriv (law_ne b.signal) g s)
    (hc.intervalIntegrable (leftLim T u) (T u))
  rw [b.spike_integral ha hb hu, ← intervalIntegral.integral_of_le (left_le b.ordered hx),
    h, neg_sub, inner_sub_right]

#print axioms spike_mem
#print axioms atom
#print axioms fiber
#print axioms spike_integral
#print axioms spike_eval
end Regular
end MainPaper.Strict
