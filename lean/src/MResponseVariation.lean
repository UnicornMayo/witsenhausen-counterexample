import MResponseLimit
import MResponseDom
import MResponseRiskUniform

noncomputable section
namespace MainPaper.Response
open Set MeasureTheory MainPaper.Carry MainPaper.Strict Function Filter Topology AppendixF Real
open AppendixA (risk)
set_option maxHeartbeats 1800000

private theorem vary {μ : ℝ → Measure ℝ} [∀ ε, IsFiniteMeasure (μ ε)]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : μ 0 = ν)
    (hne : ∀ ε, μ ε ≠ 0) (hν : ν ≠ 0)
    {H : Hilb ν} {H₀ : ℝ → ℝ} (hH : ⇑H =ᵐ[obs ν] H₀)
    (hp : ∀ y, Tendsto (fun ε => Mix.p (μ ε) y) (𝓝[≠] 0) (𝓝 (Mix.p ν y)))
    (hh : ∀ y, Tendsto (fun ε => (Mix.p (μ ε) y * (Mix.g (μ ε) y - Mix.g ν y)) / ε)
      (𝓝[≠] 0) (𝓝 (H₀ y)))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ᶠ ε in 𝓝[≠] 0, ∀ y, c * exp (-(9/16)*y^2) ≤ Mix.p (μ ε) y)
    (hu : ∀ᶠ ε in 𝓝[≠] 0, ∀ y,
      |(Mix.p (μ ε) y * (Mix.g (μ ε) y - Mix.g ν y)) / ε| ≤ C * exp (-(3/8)*y^2)) :
    (∀ s : ℝ, Tendsto (fun p : ℝ × ℝ =>
      (risk (Mix.g (μ p.1)) p.2 - risk (Mix.g (μ 0)) p.2) / p.1)
      ((𝓝[≠] 0) ×ˢ (𝓝 s)) (𝓝 (-2 * inner ℝ (kernel hν s) H))) ∧
    ∀ I : Set ℝ, IsCompact I → TendstoUniformlyOn
      (fun ε s => (risk (Mix.g (μ ε)) s - risk (Mix.g (μ 0)) s) / ε)
      (fun s => -2 * inner ℝ (kernel hν s) H) (𝓝[≠] 0) I := by
  subst ν
  exact ⟨risk_variation hne hH hp hh hc hC hl hu,
    fun _ hI => risk_uniform hne hH hp hh hc hC hl hu hI⟩

def fitted (μ : Measure ℝ) : ℝ → ℝ := risk (Mix.g μ)

theorem fitted_cont {μ : Measure ℝ} [IsFiniteMeasure μ] (hn : μ ≠ 0) :
    Continuous (fitted μ) :=
  continuous_iff_continuousAt.mpr fun s => ((Mix.estimator hn).risk_diff s).continuousAt

variable {ι : Type} [Fintype ι] {a : ℝ} {Q T : ℝ → ℝ}
theorem variation (b : Regular Q T a) {u : ι → ℝ} (hi : Injective u)
    (hu : ∀ i, u i ∈ U) (z : ι → ℝ) :
    let e := fun ε => fitted (law T u z ε)
    let D := fun s => -2 * inner ℝ (kernel (law_ne b.signal) s) (∑ j, z j • W b u j)
    (∀ s, Tendsto (fun p : ℝ × ℝ => (e p.1 p.2 - e 0 p.2)/p.1)
      ((𝓝[≠] 0) ×ˢ (𝓝 s)) (𝓝 (D s))) ∧
    ∀ I : Set ℝ, IsCompact I → TendstoUniformlyOn
      (fun ε s => (e ε s - e 0 s) / ε) D (𝓝[≠] 0) I := by
  obtain ⟨c,C,hc,hC,hl,hb⟩ := dom b hi hu z
  exact vary (μ := law T u z) (law_base T u z) (nonzero b.signal u z) (law_ne b.signal)
    (residual_ae b u z) (p_limit b hi hu z) (residual_limit b hi hu z) hc hC hl hb

#print axioms variation
end MainPaper.Response
