import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Topology
import MRigidEntire

/-! Stationarity and the identity theorem on the real axis. We only need a
positive probability of agreement. The law need not have a density. -/
noncomputable section
namespace MainPaper.Rigid
open MeasureTheory Set Filter AppendixA AppendixF
set_option maxHeartbeats 1300000

/-- Two distinct entire functions disagree almost everywhere under any
nonatomic real measure, including singular measures. -/
theorem entire_ne_ae {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : f ≠ g) (μ : Measure ℝ) [NullSingletonClass μ] :
    ∀ᵐ (x : ℝ) ∂μ, f ↑x ≠ g ↑x := by
  have hf' : AnalyticOnNhd ℂ f univ := fun s _ => hf.analyticAt s
  have hg' : AnalyticOnNhd ℂ g univ := fun s _ => hg.analyticAt s
  have he := (hf'.eqOn_or_eventually_ne_of_preconnected hg' isPreconnected_univ).resolve_left
    (fun e => h ((eqOn_univ f g).mp e))
  let ν := μ.map Complex.ofReal
  have : NullSingletonClass ν := by
    refine ⟨fun z => ?_⟩
    rw [show ν = μ.map Complex.ofReal from rfl,
      Measure.map_apply Complex.measurable_ofReal (measurableSet_singleton z)]
    apply Set.Subsingleton.measure_zero
    intro x hx y hy
    exact Complex.ofReal_injective ((show (x : ℂ) = z from hx).trans
      (show (y : ℂ) = z from hy).symm)
  have hn : ae ν ≤ codiscreteWithin (univ : Set ℂ) := by
    simpa only [Measure.restrict_univ] using
      (ae_restrict_le_codiscreteWithin (μ := ν) (U := univ) MeasurableSet.univ)
  exact ae_of_ae_map Complex.measurable_ofReal.aemeasurable (he.filter_mono hn)

/-- Stationary inverse of the sender, defined from the fitted risk. -/
def inverse (a : ℝ) (μ : Measure ℝ) (s : ℝ) :=
  s + deriv (risk (Mix.g μ)) s / (2*a)

theorem entire_inverse (a : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℝ, f (s : ℂ) = ↑(inverse a μ s) := by
  obtain ⟨u,hu,he⟩ := entire_derivative (μ := μ)
  refine ⟨fun z => z + u z / (2*(a : ℂ)), differentiable_id.add (hu.div_const _), ?_⟩
  intro s
  simp [inverse,he]

theorem inverse_continuous (a : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Continuous (inverse a μ) := by
  obtain ⟨f,hf,he⟩ := entire_inverse a μ
  have h : inverse a μ = fun s : ℝ => (f s).re := by funext x; simp [he]
  rw [h]
  exact Complex.continuous_re.comp (hf.continuous.comp Complex.continuous_ofReal)

/-- The action moment alone is needed for identification. -/
structure Stationary (a : ℝ) (P : Measure (ℝ × ℝ)) : Prop where
  pos : 0 < a
  moment : Integrable (fun v => v^2) P.snd
  relation : ∀ᵐ p ∂P, p.1 = inverse a P.snd p.2

variable {a : ℝ} {P : Measure (ℝ × ℝ)}

/-- Since the state is a function of the action, an action atom would
give a state atom. -/
theorem Stationary.action_diffuse (h : Stationary a P) [NullSingletonClass P.fst] :
    NullSingletonClass P.snd := by
  refine ⟨fun v => ?_⟩
  rw [Measure.snd_apply (measurableSet_singleton v)]
  apply le_antisymm _ bot_le
  calc
    _ ≤ P (Prod.fst ⁻¹' {inverse a P.snd v}) := by
      apply measure_mono_ae
      filter_upwards [h.relation] with p hp
      intro hv
      exact hp.trans (congrArg (inverse a P.snd) (show p.2 = v from hv))
    _ = 0 := by rw [← Measure.fst_apply (measurableSet_singleton _), measure_singleton]

theorem Stationary.reconstruct [IsProbabilityMeasure P] (h : Stationary a P) :
    P.snd.map (fun v => (inverse a P.snd v, v)) = P := by
  have hm : Measurable (fun v => (inverse a P.snd v, v)) :=
    (inverse_continuous a P.snd).measurable.prodMk measurable_id
  change (P.map Prod.snd).map (fun v => (inverse a P.snd v, v)) = P
  rw [Measure.map_map hm measurable_snd]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [h.relation] with p hp
  exact Prod.ext hp.symm rfl
end MainPaper.Rigid
