import MRigidEntire
import Mathlib.Analysis.Complex.HasPrimitives

/-! The risk itself extends to the complex plane. This is the assertion
immediately before Proposition 2.2, with no moment hypothesis on the prior. -/
noncomputable section
namespace MainPaper.Rigid
open MeasureTheory Set AppendixA AppendixF

/-- A finite nonzero action measure may be normalized without changing
the estimator. Integrate the entire derivative with the value fixed at zero. -/
theorem entire_risk {μ : Measure ℝ} [IsFiniteMeasure μ] (hp : μ ≠ 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℝ, F (s : ℂ) = ↑(risk (Mix.g μ) s) := by
  let ν := (μ univ)⁻¹ • μ
  have : NeZero μ := ⟨hp⟩
  have : IsProbabilityMeasure ν := isProbabilityMeasureSMul
  have hg : Mix.g ν = Mix.g μ := by
    rw [Kernel.norm_fit (IsProbabilityMeasure.ne_zero ν),Kernel.norm_fit hp,
      measure_univ, inv_one, one_smul]
  obtain ⟨f,hf,he⟩ := entire_derivative (μ:=ν)
  rw [hg] at he
  obtain ⟨F,h0,hF⟩ := hf.isExactOn_univ.with_val_at 0 (↑(risk (Mix.g μ) 0) : ℂ)
  refine ⟨F,fun z => (hF z (mem_univ _)).differentiableAt,?_⟩
  let d := fun s : ℝ => F ↑s - (↑(risk (Mix.g μ) s) : ℂ)
  have hd (s : ℝ) : HasDerivAt d 0 s := by
    have ha := (hF ↑s (mem_univ _)).comp_ofReal
    rw [he] at ha
    have hb := ((Mix.estimator hp).risk_diff s).differentiableAt.hasDerivAt.ofReal_comp
    exact (ha.sub hb).congr_deriv (sub_self _)
  intro s
  have hc := is_const_of_deriv_eq_zero (f := d) (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  exact sub_eq_zero.mp (by simpa [d,h0] using hc)
#print axioms entire_risk
end MainPaper.Rigid
