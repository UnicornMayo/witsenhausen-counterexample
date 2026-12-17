import MOrderedGaussian
import MOrderedCompressMean

/-! Pooling finitely many positive action measures. The integrated
posterior minimum is exactly the difference of the fitted risks. -/
noncomputable section
namespace MainPaper.Ordered
open MeasureTheory Set AppendixA AppendixD.Bayes AppendixF
set_option maxHeartbeats 2000000

def GaRisk (μ : Measure ℝ) := ∫ s, risk (Mix.g μ) s ∂μ
def wt (μ : ℕ → Measure ℝ) (y : ℝ) (i : ℕ) := Mix.p (μ i) y
def target (μ : ℕ → Measure ℝ) (y : ℝ) (i : ℕ) := Mix.g (μ i) y

theorem wt_nonneg (μ : ℕ → Measure ℝ) (y : ℝ) (i : ℕ) : 0 ≤ wt μ y i :=
  integral_nonneg (fun x => (lk_pos id y x).le)

variable {n : ℕ} {μ : ℕ → Measure ℝ}

theorem pool_finite (hfin : ∀ i < n, IsFiniteMeasure (μ i)) :
    IsFiniteMeasure (∑ i ∈ Finset.range n, μ i) := by
  constructor
  rw [Measure.finsetSum_apply]
  refine ENNReal.sum_lt_top.mpr fun i hi => ?_
  have := hfin i (Finset.mem_range.mp hi)
  exact measure_lt_top _ _

theorem pool_pos (hn : 0 < n) (hpos : ∀ i < n, μ i ≠ 0) :
    (∑ i ∈ Finset.range n, μ i) ≠ 0 := by
  rw [← Measure.measure_univ_pos,Measure.finsetSum_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_range.mpr hn))
  exact Mix.mass (hpos 0 hn)

theorem pool_density (hfin : ∀ i < n, IsFiniteMeasure (μ i)) (y : ℝ) :
    Mix.p (∑ i ∈ Finset.range n, μ i) y = mass (wt μ y) (Finset.range n) := by
  unfold Mix.p den
  rw [integral_finsetSum_measure]
  · rfl
  intro i hi
  have := hfin i (Finset.mem_range.mp hi)
  exact lk_int measurable_id y

theorem pool_mean (hfin : ∀ i < n, IsFiniteMeasure (μ i)) (hpos : ∀ i < n, μ i ≠ 0)
    (y : ℝ) : Mix.g (∑ i ∈ Finset.range n, μ i) y =
      mean (wt μ y) (target μ y) (Finset.range n) := by
  rw [Mix.g,pool_density hfin,mean,Mix.q,integral_finsetSum_measure]
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have := hfin i (Finset.mem_range.mp hi)
    rw [wt,target,mul_comm,Mix.g_mul (hpos i (Finset.mem_range.mp hi))]
    rfl
  intro i hi
  have := hfin i (Finset.mem_range.mp hi)
  exact Mix.q_int _ _

theorem pool_point (hfin : ∀ i < n, IsFiniteMeasure (μ i)) (hpos : ∀ i < n, μ i ≠ 0)
    (y : ℝ) :
    best (wt μ y) (target μ y) (Finset.range n) =
      (∑ i ∈ Finset.range n, Mix.p (μ i) y * (Mix.g (μ i) y)^2) -
      Mix.p (∑ i ∈ Finset.range n, μ i) y * (Mix.g (∑ i ∈ Finset.range n, μ i) y)^2 := by
  rw [pool_mean hfin hpos,pool_density hfin,eq_sub_iff_add_eq]
  simpa only [loss,sub_zero,wt,target] using
    (loss_split (wt μ y) (target μ y) (wt_nonneg μ y) (Finset.range n) 0).symm

theorem pool_int (hn : 0 < n) (hfin : ∀ i < n, IsFiniteMeasure (μ i))
    (hpos : ∀ i < n, μ i ≠ 0) (h2 : ∀ i < n, Integrable (fun x => x^2) (μ i)) :
    Integrable (fun y => best (wt μ y) (target μ y) (Finset.range n)) volume := by
  have := pool_finite hfin
  have hm : Integrable (fun x => x^2) (∑ i ∈ Finset.range n, μ i) :=
    integrable_finsetSum_measure.mpr (fun i hi => h2 i (Finset.mem_range.mp hi))
  simp_rw [pool_point hfin hpos]
  apply Integrable.sub _ (int_p_g_sq (pool_pos hn hpos) hm)
  refine integrable_finsetSum _ fun i hi => ?_
  have := hfin i (Finset.mem_range.mp hi)
  exact int_p_g_sq (hpos i (Finset.mem_range.mp hi)) (h2 i (Finset.mem_range.mp hi))

theorem pool_risk (hn : 0 < n) (hfin : ∀ i < n, IsFiniteMeasure (μ i))
    (hpos : ∀ i < n, μ i ≠ 0) (h2 : ∀ i < n, Integrable (fun x => x^2) (μ i)) :
    GaRisk (∑ i ∈ Finset.range n, μ i) - (∑ i ∈ Finset.range n, GaRisk (μ i)) =
      ∫ y, best (wt μ y) (target μ y) (Finset.range n) := by
  have := pool_finite hfin
  have hm : Integrable (fun x => x^2) (∑ i ∈ Finset.range n, μ i) :=
    integrable_finsetSum_measure.mpr (fun i hi => h2 i (Finset.mem_range.mp hi))
  have hh (i) (hi : i ∈ Finset.range n) :
      Integrable (fun y => Mix.p (μ i) y * (Mix.g (μ i) y)^2) volume := by
    have := hfin i (Finset.mem_range.mp hi)
    exact int_p_g_sq (hpos i (Finset.mem_range.mp hi)) (h2 i (Finset.mem_range.mp hi))
  have he (i) (hi : i ∈ Finset.range n) :
      GaRisk (μ i) = (∫ s, s^2 ∂μ i) - ∫ y, Mix.p (μ i) y * (Mix.g (μ i) y)^2 := by
    have := hfin i (Finset.mem_range.mp hi)
    exact risk_eq (hpos i (Finset.mem_range.mp hi)) (h2 i (Finset.mem_range.mp hi))
  simp_rw [pool_point hfin hpos]
  rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,GaRisk,risk_eq (pool_pos hn hpos) hm,
    integral_finsetSum_measure (fun i hi => h2 i (Finset.mem_range.mp hi)),
    integral_sub (integrable_finsetSum _ hh) (int_p_g_sq (pool_pos hn hpos) hm),
    integral_finsetSum _ hh]
  ring

#print axioms pool_mean
#print axioms pool_int
#print axioms pool_risk
end MainPaper.Ordered
