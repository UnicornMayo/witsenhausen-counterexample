import FCloud
import FRefit
import FSignedDerivative

/-! Connect the finite-index posterior with the fitted estimator on the
action law, and give the observation-space and action-space formulations
of the refitting identity together. -/
noncomputable section
namespace AppendixF
open MeasureTheory AppendixA AppendixD.Bayes
set_option maxHeartbeats 2000000

theorem Spread.g_atom {ι : Type*} [Fintype ι] {m : ι → ℝ} (s : ι → ℝ)
    (hm : ∀ i, 0 < m i) : Mix.g (Spread.atom m s) = Post.g m s := by
  funext y
  rw [Mix.g,Spread.p_atom s hm]
  unfold Post.g Post.T Mix.q Spread.atom
  rw [integral_finsetSum_measure (fun i _ =>
    (Mix.q_int _ y).smul_measure ENNReal.ofReal_ne_top)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hm i).le,integral_dirac,smul_eq_mul]
  ring

namespace Mix
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem refitting (hm : μ ≠ 0) (hn : ν ≠ 0) (h2 : Integrable (fun x => x^2) ν) :
    (∀ y, g ν y - g μ y = deriv (fun t => Real.log (1+u μ ν t)) y) ∧
    (∀ y, signedU μ (ν.toSignedMeasure - μ.toSignedMeasure) y = p μ y * deriv (u μ ν) y) ∧
    Integrable (risk (g μ)) ν ∧ Integrable (risk (g ν)) ν ∧
    Integrable (fun y => p μ y * (deriv (u μ ν) y)^2 / (1+u μ ν y)) volume ∧
    gain μ ν = ∫ y, p μ y * (deriv (u μ ν) y)^2 / (1+u μ ν y) :=
  ⟨fun y => (log_deriv hm hn y).deriv.symm, difference_identity hm ν,
    (joint_risk (estimator hm) h2).risk_int, (joint_risk (estimator hn) h2).risk_int,
    refit_int hm hn h2,refit hm hn h2⟩
#print axioms refitting
end Mix
end AppendixF
