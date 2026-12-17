import MResponseRiskRow
import MStrictKernelDiff

/-! The first variation in Corollary 3.4. The action and the perturbation
parameter converge independently, allowing moving minimizing actions. -/
noncomputable section
namespace MainPaper.Response
open MeasureTheory Real Filter Topology AppendixA AppendixF MainPaper.Strict
set_option maxHeartbeats 1800000

theorem risk_limit_inner {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hn : ν ≠ 0) {H : Hilb ν} {H₀ : ℝ → ℝ} (hH : ⇑H =ᵐ[obs ν] H₀) (s : ℝ) :
    (∫ y, -2 * K ν s y * (H₀ y / Mix.p ν y)) = -2 * inner ℝ (kernel hn s) H := by
  have hmeas : Measurable (fun y => (Mix.p ν y)⁻¹) := (MainPaper.Ordered.p_meas ν).inv
  have he : inner ℝ (kernel hn s) H = ∫ y, H₀ y * K ν s y ∂obs ν := by
    rw [real_inner_comm, inner_kernel]
    exact integral_congr_ae (hH.mono fun _ h => congrArg (· * _) h)
  rw [he, obs, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (Mix.p_pos hn _).le), smul_eq_mul,
    div_eq_mul_inv]
  ring

variable {μ : ℝ → Measure ℝ} [∀ ε, IsFiniteMeasure (μ ε)]

theorem quotient_limit (hne : ∀ ε, μ ε ≠ 0) {y h : ℝ}
    (hp : Tendsto (fun ε => Mix.p (μ ε) y) (𝓝[≠] 0) (𝓝 (Mix.p (μ 0) y)))
    (hh : Tendsto (fun ε => (Mix.p (μ ε) y * (Mix.g (μ ε) y - Mix.g (μ 0) y)) / ε)
      (𝓝[≠] 0) (𝓝 h)) :
    Tendsto (fun ε => quotient μ ε y) (𝓝[≠] 0) (𝓝 (h / Mix.p (μ 0) y)) := by
  refine (hh.div hp (Mix.p_pos (hne 0) y).ne').congr (fun ε => ?_)
  simp only [quotient, Pi.div_apply]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ (Mix.p_pos (hne ε) y).ne']

theorem riskRow_limit (hne : ∀ ε, μ ε ≠ 0) {y h : ℝ}
    (hp : Tendsto (fun ε => Mix.p (μ ε) y) (𝓝[≠] 0) (𝓝 (Mix.p (μ 0) y)))
    (hh : Tendsto (fun ε => (Mix.p (μ ε) y * (Mix.g (μ ε) y - Mix.g (μ 0) y)) / ε)
      (𝓝[≠] 0) (𝓝 h)) (s : ℝ) :
    Tendsto (fun p : ℝ × ℝ => riskRow μ p.1 p.2 y) ((𝓝[≠] 0) ×ˢ (𝓝 s))
      (𝓝 (-2 * K (μ 0) s y * (h / Mix.p (μ 0) y))) := by
  let F := (𝓝[≠] (0:ℝ)) ×ˢ (𝓝 s)
  have ht : Tendsto Prod.snd F (𝓝 s) := tendsto_snd
  have he : Tendsto Prod.fst F (𝓝[≠] 0) := tendsto_fst
  have he' := he.mono_right nhdsWithin_le_nhds
  have hq := (quotient_limit hne hp hh).comp he
  have hk := (K_deriv (μ 0) s y).continuousAt.tendsto.comp ht
  have hφ := (show Continuous (fun t => phi (y-t)) by unfold phi; fun_prop).continuousAt
    (x:=s) |>.tendsto.comp ht
  have hv := ((tendsto_const_nhds (x:=(-2:ℝ)) |>.mul hk).mul hq).add
    ((he'.mul (hq.pow 2)).mul hφ)
  simpa only [zero_mul, add_zero, Function.comp_def, riskRow] using hv

theorem risk_variation (hne : ∀ ε, μ ε ≠ 0)
    {H : Hilb (μ 0)} {H₀ : ℝ → ℝ} (hH : ⇑H =ᵐ[obs (μ 0)] H₀)
    (hp : ∀ y, Tendsto (fun ε => Mix.p (μ ε) y) (𝓝[≠] 0) (𝓝 (Mix.p (μ 0) y)))
    (hh : ∀ y, Tendsto (fun ε => (Mix.p (μ ε) y * (Mix.g (μ ε) y - Mix.g (μ 0) y)) / ε)
      (𝓝[≠] 0) (𝓝 (H₀ y)))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ᶠ ε in 𝓝[≠] 0, ∀ y, c * exp (-(9/16)*y^2) ≤ Mix.p (μ ε) y)
    (hu : ∀ᶠ ε in 𝓝[≠] 0, ∀ y,
      |(Mix.p (μ ε) y * (Mix.g (μ ε) y - Mix.g (μ 0) y)) / ε| ≤ C * exp (-(3/8)*y^2))
    (s : ℝ) :
    Tendsto (fun p : ℝ × ℝ =>
      (risk (Mix.g (μ p.1)) p.2 - risk (Mix.g (μ 0)) p.2) / p.1)
      ((𝓝[≠] 0) ×ˢ (𝓝 s)) (𝓝 (-2 * inner ℝ (kernel (hne 0) s) H)) := by
  let M := |s| + 1
  obtain ⟨B,hB,hk⟩ := kernel_upper (hne 0) (show 0 ≤ M by unfold M; positivity)
  let D := 2*B*(C/c) + (C/c)^2*(phi 0 * exp (4*M^2))
  have hi := (integrable_exp_neg_mul_sq (b:=1/16) (by norm_num)).const_mul D
  have hs : ∀ᶠ t in 𝓝 s, |t| ≤ M :=
    Filter.mem_of_superset (continuous_abs.continuousAt (Iio_mem_nhds
      (show |s| < M by unfold M; linarith))) (fun t h => (show |t| < M from h).le)
  have he : ∀ᶠ ε in 𝓝[≠] (0:ℝ), |ε| ≤ 1 :=
    (show ∀ᶠ ε in 𝓝 (0:ℝ), |ε| ≤ 1 from
      Filter.mem_of_superset (continuous_abs.continuousAt (Iio_mem_nhds
        (by norm_num : |(0:ℝ)| < 1))) (fun x hx => (show |x| < 1 from hx).le)).filter_mono
        nhdsWithin_le_nhds
  have hz : ∀ᶠ ε in 𝓝[≠] (0:ℝ), ε ≠ 0 := self_mem_nhdsWithin
  rw [← risk_limit_inner (hne 0) hH s]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F:=fun p : ℝ × ℝ => riskRow μ p.1 p.2) (l:=(𝓝[≠] 0) ×ˢ (𝓝 s))
    (f:=fun y => -2 * K (μ 0) s y * (H₀ y / Mix.p (μ 0) y))
    (fun y => D * exp (-(1/16)*y^2))
    (.of_forall fun p => (riskRow_meas μ p.1 p.2).aestronglyMeasurable) ?_ hi
    (ae_of_all _ fun y => riskRow_limit hne (hp y) (hh y) s)).congr' ?_
  · filter_upwards [tendsto_fst.eventually hl, tendsto_fst.eventually hu,
      tendsto_fst.eventually he, tendsto_snd.eventually hs] with p h1 h2 h3 h4
    exact ae_of_all _ fun y => riskRow_bound hc hC hB h3 h4 (h1 y) (h2 y) (hk p.2 h4 y)
  filter_upwards [tendsto_fst.eventually hz] with p h
  exact (riskRow_eq hne h p.2).symm

#print axioms risk_limit_inner
#print axioms quotient_limit
#print axioms riskRow_limit
#print axioms risk_variation
end MainPaper.Response
