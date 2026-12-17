import MResponseRisk
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Uniformity on compact action sets in the risk expansion of Corollary 3.4. -/
noncomputable section
namespace MainPaper.Response
open MeasureTheory Filter Topology AppendixA AppendixF MainPaper.Strict

theorem compact_variation {F : ℝ → ℝ → ℝ} {A : ℝ → ℝ} (ha : Continuous A)
    (h : ∀ s, Tendsto (fun p : ℝ × ℝ => F p.1 p.2) ((𝓝[≠] 0) ×ˢ 𝓝 s) (𝓝 (A s)))
    {I : Set ℝ} (hi : IsCompact I) : TendstoUniformlyOn F A (𝓝[≠] 0) I := by
  have hl : TendstoLocallyUniformly F A (𝓝[≠] 0) := by
    apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
    intro s
    have hA : Tendsto (fun p : ℝ × ℝ => A p.2) ((𝓝[≠] 0) ×ˢ 𝓝 s) (𝓝 (A s)) :=
      ha.continuousAt.tendsto.comp tendsto_snd
    exact (hA.prodMk_nhds (h s)).mono_right (nhds_le_uniformity _)
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hi).mp
    hl.tendstoLocallyUniformlyOn

theorem risk_uniform {μ : ℝ → Measure ℝ} [∀ ε, IsFiniteMeasure (μ ε)]
    (hne : ∀ ε, μ ε ≠ 0) {H : Hilb (μ 0)} {H₀ : ℝ → ℝ} (hH : ⇑H =ᵐ[obs (μ 0)] H₀)
    (hp : ∀ y, Tendsto (fun ε => Mix.p (μ ε) y) (𝓝[≠] 0) (𝓝 (Mix.p (μ 0) y)))
    (hh : ∀ y, Tendsto (fun ε => (Mix.p (μ ε) y * (Mix.g (μ ε) y - Mix.g (μ 0) y)) / ε)
      (𝓝[≠] 0) (𝓝 (H₀ y)))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ᶠ ε in 𝓝[≠] 0, ∀ y, c * Real.exp (-(9/16)*y^2) ≤ Mix.p (μ ε) y)
    (hu : ∀ᶠ ε in 𝓝[≠] 0, ∀ y,
      |(Mix.p (μ ε) y * (Mix.g (μ ε) y - Mix.g (μ 0) y)) / ε| ≤ C * Real.exp (-(3/8)*y^2))
    {I : Set ℝ} (hi : IsCompact I) :
    TendstoUniformlyOn
      (fun ε s => (risk (Mix.g (μ ε)) s - risk (Mix.g (μ 0)) s) / ε)
      (fun s => -2 * inner ℝ (kernel (hne 0) s) H) (𝓝[≠] 0) I := by
  refine compact_variation ?_ (risk_variation hne hH hp hh hc hC hl hu) hi
  apply continuous_const.mul
  simp_rw [real_inner_comm H]
  exact continuous_iff_continuousAt.mpr fun s =>
    (inner_kernel_deriv (hne 0) H s).continuousAt

#print axioms compact_variation
#print axioms risk_uniform
end MainPaper.Response
