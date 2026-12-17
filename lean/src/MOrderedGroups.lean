import MOrderedMain
import MOrderedPool

/-! The integrated consequence of Theorem 2.1 for arbitrary nonzero
groups of finite second moment with ordered supports. -/
noncomputable section
namespace MainPaper.Ordered
open MeasureTheory Finset AppendixF
set_option maxHeartbeats 2000000

def penalty (μ ν : Measure ℝ) :=
  ∫ y, Mix.p μ y*Mix.p ν y/(Mix.p μ y+Mix.p ν y)*(Mix.g μ y-Mix.g ν y)^2

def increment (μ : ℕ → Measure ℝ) (i j : ℕ) (y : ℝ) := Γ (wt μ y) (target μ y) i j

theorem next_integral (μ : ℕ → Measure ℝ) (i : ℕ) :
    (∫ y, increment μ i (i+1) y) = penalty (μ i) (μ (i+1)) := by
  apply integral_congr_ae
  filter_upwards with y
  rw [increment,adjacent (wt_nonneg _ _),wt,wt,target,target,sub_sq_comm]
  ring

variable {μ : ℕ → Measure ℝ} {n : ℕ}
    (hf : ∀ i < n, IsFiniteMeasure (μ i)) (hp : ∀ i < n, μ i ≠ 0)
    (h₂ : ∀ i < n, Integrable (fun x => x^2) (μ i))
include hf hp h₂

theorem int_R (l r : ℕ) (hr : r ≤ n) :
    Integrable (fun y => R (wt μ y) (target μ y) l r) volume := by
  let s := Ico l r
  have hn (i : ℕ) (hi : i ∈ s) : i < n := lt_of_lt_of_le (mem_Ico.mp hi).2 hr
  have hw (i : ℕ) (hi : i ∈ s) : Measurable (fun y => wt μ y i) := by
    have := hf i (hn i hi)
    exact p_meas _
  have hg (i : ℕ) (hi : i ∈ s) : Measurable (fun y => target μ y i) := by
    have := hf i (hn i hi)
    exact g_meas _
  have hm : Measurable (fun y => mean (wt μ y) (target μ y) s) := by
    unfold mean mass
    exact (Finset.measurable_fun_sum _ (fun i hi => (hw i hi).mul (hg i hi))).div
      (Finset.measurable_fun_sum _ hw)
  have hb : Measurable (fun y => best (wt μ y) (target μ y) s) := by
    unfold best loss
    exact Finset.measurable_fun_sum _ fun i hi => (hw i hi).mul (((hg i hi).sub hm).pow_const 2)
  have hi : Integrable (fun y => loss (wt μ y) (target μ y) s 0) volume := by
    unfold loss
    simp only [sub_zero]
    refine integrable_finsetSum _ fun i h => ?_
    have := hf i (hn i h)
    exact int_p_g_sq (hp i (hn i h)) (h₂ i (hn i h))
  refine hi.mono_nonneg hb.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    (ae_of_all _ fun y => (minimum _ _ (wt_nonneg μ y) s).2 ⟨0,rfl⟩)
  unfold R best loss
  exact sum_nonneg fun i _ => mul_nonneg (wt_nonneg μ y i) (sq_nonneg _)

theorem int_increment (i j : ℕ) (hj : j < n) :
    Integrable (increment μ i j) volume :=
  ((int_R hf hp h₂ i _ hj).sub (int_R hf hp h₂ i _ hj.le)).sub
    ((int_R hf hp h₂ (i+1) _ hj).sub (int_R hf hp h₂ (i+1) _ hj.le))

theorem integrated (hn : 0 < n) :
    GaRisk (∑ i ∈ range n, μ i) - (∑ i ∈ range n, GaRisk (μ i)) =
      (∑ i ∈ range (n-1), penalty (μ i) (μ (i+1))) +
      ∑ j ∈ range (n-1), ∑ i ∈ range j, ∫ y, increment μ i (j+1) y := by
  rw [pool_risk hn hf hp h₂]
  simp_rw [telescope]
  have hi := fun j (hj : j ∈ range n) i (_ : i ∈ range j) =>
    int_increment hf hp h₂ i j (mem_range.mp hj)
  change (∫ y, ∑ j ∈ range n, ∑ i ∈ range j, increment μ i j y) = _
  rw [integral_finsetSum _ (fun j hj => integrable_finsetSum _ (hi j hj))]
  rw [sum_congr (s₂:=range n) rfl (fun j hj => integral_finsetSum _ (hi j hj))]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sum_range_succ',Nat.succ_sub_one]
  simp only [range_zero,sum_empty,add_zero]
  simp_rw [sum_range_succ,next_integral]
  rw [sum_add_distrib,add_comm]

omit h₂ in
theorem increment_nonneg (hs : OrderedSupports μ n) {i j : ℕ} (hi : i < j) (hj : j < n) (y : ℝ) :
    0 ≤ increment μ i j y := by
  have ho : Asc (target μ y) n := by
    intro l r hl hr
    rcases hl.eq_or_lt with he|he
    · rw [he]
    exact g_ordered hf hp hs he hr y
  exact (gamma_le (wt_nonneg μ y) ho hi hj).1

theorem adjacent_lower (hn : 0 < n) (hs : OrderedSupports μ n) :
    (∑ i ∈ range n, GaRisk (μ i)) + (∑ i ∈ range (n-1), penalty (μ i) (μ (i+1))) ≤
      GaRisk (∑ i ∈ range n, μ i) := by
  rw [add_comm,← le_sub_iff_add_le,integrated hf hp h₂ hn]
  apply le_add_of_nonneg_right
  refine sum_nonneg fun j hj => sum_nonneg fun i hi => integral_nonneg fun y => ?_
  have hj' := mem_range.mp hj
  have hi' := mem_range.mp hi
  exact increment_nonneg hf hp hs (by omega) (by omega) y

#print axioms integrated
#print axioms increment_nonneg
#print axioms adjacent_lower
end MainPaper.Ordered
