import MContinueBase

/-! Gaussian observation weights and the two conditional targets in Theorem 5.3. -/

noncomputable section
namespace MainPaper.Continue
open MeasureTheory AppendixF AppendixA MainPaper.Ordered MainPaper.Budget
set_option maxHeartbeats 1400000

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem p_int (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (Mix.p μ) volume := by
  have h := AppendixD.Bayes.weighted_joint measurable_id measurable_const
    (integrable_const (μ := μ) (1 : ℝ))
  unfold Mix.p AppendixD.Bayes.den
  simpa only [Function.uncurry, mul_one] using! h.integral_prod_right

/-- A linearly growing estimator is square integrable also at a newly added atom.
Use its Gaussian risk at that atom and the constant target. -/
theorem shifted_sq {f : ℝ → ℝ} (hf : Estimator f) (t : ℝ) :
    Integrable (fun y ↦ phi (y-t) * (f y)^2) volume := by
  have hφ := Tail.int_phi.comp_sub_right t
  have hr : Integrable (fun y ↦ (f y - t)^2 * phi (y-t)) volume := by
    simpa only [riskAt, AppendixA.err, add_sub_cancel] using (hf.int_risk t).comp_sub_right t
  refine ((hr.add (hφ.const_mul (t^2))).const_mul 2).mono_nonneg
    (hφ.aestronglyMeasurable.mul (hf.measurable.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ mul_nonneg (phi_pos _).le (sq_nonneg _)) ?_
  refine ae_of_all _ fun y ↦ ?_
  change phi (y-t) * (f y)^2 ≤ 2*((f y - t)^2 * phi (y-t) + t^2 * phi (y-t))
  linarith only [mul_nonneg (phi_pos (y-t)).le (sq_nonneg (f y-2*t))]

theorem data (hp : μ ≠ 0) (h₂ : Integrable (fun x ↦ x^2) μ) (t : ℝ) :
    Budget.Data (weights μ t) (targets μ t) := by
  have hn (i : Bool) (y : ℝ) : 0 ≤ weights μ t i y := by
    cases i
    · exact (Mix.p_pos hp y).le
    exact (phi_pos _).le
  have hi (i : Bool) : Integrable (weights μ t i) volume := by
    cases i
    · exact p_int μ
    exact Tail.int_phi.comp_sub_right t
  have htot : Integrable (total (weights μ t)) volume :=
    integrable_finsetSum _ fun i _ ↦ hi i
  have hpos (y : ℝ) : 0 ≤ total (weights μ t) y :=
    Finset.sum_nonneg fun i _ ↦ hn i y
  refine ⟨hn, hi, fun i ↦ ?_⟩
  have hm : Measurable (targets μ t i) := by
    cases i
    · exact g_meas _
    exact measurable_const
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply (weighted_int htot hpos _).mpr
  cases i
  · simp only [total, Fintype.sum_bool, weights, targets, add_mul]
    exact (shifted_sq (Mix.estimator hp) t).add (int_p_g_sq hp h₂)
  exact htot.mul_const (t^2)

theorem p_atom (t : ℝ) {k : ℝ} (hk : 0 < k) (y : ℝ) :
    Mix.p (ENNReal.ofReal k • Measure.dirac t) y = k * phi (y-t) := by
  rw [Mix.p, AppendixD.Bayes.den, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hk.le, smul_eq_mul]
  rfl

theorem g_atom (t : ℝ) {k : ℝ} (hk : 0 < k) (y : ℝ) :
    Mix.g (ENNReal.ofReal k • Measure.dirac t) y = t := by
  rw [Mix.g, p_atom t hk, Mix.q, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hk.le, smul_eq_mul, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_pos hk (phi_pos _)).ne']

theorem costB_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) {k : ℝ} (hk : 0 < k) :
    costB μ t k = Budget.Binary.harmonic (weights μ t) (targets μ t) 1 k := by
  simp only [costB, penalty, Budget.Binary.harmonic, p_atom t hk, g_atom t hk,
    weights, targets, one_mul]

#print axioms MainPaper.Continue.data
#print axioms MainPaper.Continue.costB_eq

end MainPaper.Continue
