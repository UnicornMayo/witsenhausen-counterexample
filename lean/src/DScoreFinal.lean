import DScoreTail

/-! D.5 recognition at a switch. The hypotheses impose strict inequalities
on the initial state at the switch. Its singleton has zero Gaussian mass. -/
noncomputable section
namespace AppendixD.Switch
open Real Set MeasureTheory ProbabilityTheory AppendixA Bayes
set_option maxHeartbeats 1500000

theorem oldWeight_int {ν : Measure ℝ} [IsFiniteMeasure ν] (y c C : ℝ) :
    Integrable (oldWeight y c C) ν := by
  refine (integrable_const (exp C)).mono' ?_ (Filter.Eventually.of_forall ?_)
  · exact ((show Measurable (fun x : ℝ => exp (C-max (y-x) 0/6)) by fun_prop).indicator
      measurableSet_Ioo).aestronglyMeasurable
  intro x
  rw [Real.norm_eq_abs,oldWeight]
  by_cases h : x ∈ Ioo (y-c) (y+2.20)
  · rw [indicator_of_mem h,abs_of_pos (exp_pos _),exp_le_exp]
    linarith only [le_max_right (y-x) 0]
  rw [indicator_of_notMem h,abs_zero]
  exact (exp_pos _).le

theorem scalar_at_switch {S g : ℝ → ℝ} {s y y₀ r u v m A K C l d L c c₀ : ℝ}
    (hf : Fitted source S g)
    (hy : y₀ ≤ y) (hy₀ : 0 ≤ y₀) (hr : 2.20 ≤ r) (hc₀ : 0 ≤ c₀)
    (hv : u < v) (hk : 0 ≤ K) (hn : normSq u v ≤ K^2) (hm : m ≤ cutoff v)
    (ht : K*√(risk g s) ≤ A)
    (h : Good u m A C l d L c) (hc : c₀ ≤ c)
    (hb : ∀ x, x < y+r → l ≤ s-S x)
    (hd : ∀ x ∈ Ioo (y-c₀) (y+2.20), s-S x ≤ d+L*max (y-x) 0)
    (hright : ∀ x, y+r < x → s ≤ S x) :
    lower y₀ c₀ ≤ 5 * R ((y₀+r)/5) * exp (K*√(risk g s)-C-drift y₀ r) := by
  let μ := source.restrict (Iio (y+r))
  let ν := source.restrict (Ici (y+r))
  have hdv : μ+ν = source := by
    unfold μ ν
    rw [←compl_Iio, Measure.restrict_add_restrict_compl measurableSet_Iio]
  have hfit : FittedAt (μ+ν) (fun x => s-S x) s g := by
    rw [hdv]
    exact fit_of_bayes hf s
  have hp : μ+ν ≠ 0 := by rw [hdv]; exact NeZero.ne _
  have hm₁ := mass_bound hp (measurable_const.sub hf.measurable) hf.regular hfit h.1
    hv hk hn hm ht (oldWeight_int y c₀ C) (by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      exact sign_test h hc (hb x hx) (hd x)) (by
      have : NullSingletonClass source := nullSingletonClass_gaussianReal (by norm_num)
      unfold ν
      rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact sub_nonpos.mpr (hright x hx))
  apply source_comparison hy hy₀ hr hc₀
  have hs : Ioo (y-c₀) (y+2.20) ⊆ Iio (y+r) := fun _ hx =>
    hx.2.trans_le (add_le_add_right hr y)
  unfold μ ν oldWeight at hm₁
  rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr hs,
    measureReal_restrict_apply MeasurableSet.univ, univ_inter] at hm₁
  rw [oldWeight,integral_indicator measurableSet_Ioo]
  exact hm₁

theorem first_low {S g : ℝ → ℝ} {s y r : ℝ} (hf : Fitted source S g)
    (hy : 7.50 ≤ y) (hr : 2.20 ≤ r) (hr' : r ≤ 4.40)
    (he : risk g s ≤ 0.11 + 0.04*r^2)
    (hb : ∀ x, x < y+r → 2.58 ≤ s-S x)
    (hd : ∀ x ∈ Ioo (y-2.70) (y+2.20), s-S x ≤ 4.04+0.098*max (y-x) 0)
    (hright : ∀ x, y+r < x → s ≤ S x) : False := by
  have ht := chord_low hr hr' (risk_nonneg g s) he
  have h := scalar_at_switch hf hy (by norm_num) hr (by norm_num) (by norm_num) (by norm_num)
    score_first.2.2 score_first.1.le (by linarith only [ht,hr']) good_low le_rfl hb hd hright
  linarith only [h,lower_low,upper_first_low hr hr' ht]

theorem first_high {S g : ℝ → ℝ} {s y r : ℝ} (hf : Fitted source S g)
    (hy : 10.90 ≤ y) (hr : 2.20 ≤ r) (hr' : r ≤ 4.40)
    (he : risk g s ≤ 0.17 + 0.04*r^2)
    (hb : ∀ x, x < y+r → 2.43 ≤ s-S x)
    (hd : ∀ x ∈ Ioo (y-2.08) (y+2.20), s-S x ≤ 4.19+0.133*max (y-x) 0)
    (hright : ∀ x, y+r < x → s ≤ S x) : False := by
  have ht := chord_high hr hr' (risk_nonneg g s) he
  have h := scalar_at_switch hf hy (by norm_num) hr (by norm_num) (by norm_num) (by norm_num)
    score_first.2.2 score_first.1.le (by linarith only [ht,hr']) good_high le_rfl hb hd hright
  linarith only [h,lower_high,upper_first_high hr hr' ht]

theorem second_low {S g : ℝ → ℝ} {s y r : ℝ} (hf : Fitted source S g)
    (hy : 7.50 ≤ y) (hr : 2.20 ≤ r) (_hr' : r ≤ 4.40)
    (he : risk g s ≤ 0.212)
    (hb : ∀ x, x < y+r → 3.82 ≤ s-S x)
    (hd : ∀ x ∈ Ioo (y-2.70) (y+2.20), s-S x ≤ 5.10+0.047*max (y-x) 0)
    (hright : ∀ x, y+r < x → s ≤ S x) : False := by
  have ht := second_cap (risk_nonneg g s) he
  have h := scalar_at_switch hf hy (by norm_num) hr (by norm_num) (by norm_num) (by norm_num)
    score_second.2.2 score_second.1.le ht good_next le_rfl hb hd hright
  linarith only [h,lower_low,upper_second_low hr ht]

theorem second_high {S g : ℝ → ℝ} {s y r : ℝ} (hf : Fitted source S g)
    (hy : 10.90 ≤ y) (hr : 2.20 ≤ r) (_hr' : r ≤ 4.40)
    (he : risk g s ≤ 0.212)
    (hb : ∀ x, x < y+r → 3.82 ≤ s-S x)
    (hd : ∀ x ∈ Ioo (y-2.08) (y+2.20), s-S x ≤ 5.10+0.047*max (y-x) 0)
    (hright : ∀ x, y+r < x → s ≤ S x) : False := by
  have ht := second_cap (risk_nonneg g s) he
  have h := scalar_at_switch hf hy (by norm_num) hr (by norm_num) (by norm_num) (by norm_num)
    score_second.2.2 score_second.1.le ht good_next (by norm_num) hb hd hright
  linarith only [h,lower_high,upper_second_high hr ht]

#print axioms scalar_at_switch
#print axioms first_low
#print axioms first_high
#print axioms second_low
#print axioms second_high
end AppendixD.Switch
