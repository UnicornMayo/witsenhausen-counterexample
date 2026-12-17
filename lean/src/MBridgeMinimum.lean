import MTestMain
import MContinueRisk
import ADeriv

/-! The local-minimum application preceding Theorem 4.1. -/
noncomputable section
namespace MainPaper.Gaussian
open MeasureTheory AppendixA

theorem weighted_one (g : ℝ → ℝ) : weighted (fun _ => 1) g = risk g := by
  funext t
  rw [weighted,←Continue.one_integral]
  exact integral_congr_ae (.of_forall fun y => by simp [Continue.one,mul_comm])

def localTests (s t : ℝ) : Bool → Test
  | false => ⟨fun _ => 1,measurable_const,fun _ => zero_le_one,fun _ => le_rfl,s,0⟩
  | true => ⟨fun _ => 1,measurable_const,fun _ => zero_le_one,fun _ => le_rfl,t,1⟩

def localWeights (α : ℝ) (i : Bool) := if i then α else 1

theorem local_objective (s t α : ℝ) (g : ℝ → ℝ) :
    objective (localTests s t) (localWeights α) g = risk g s + α * deriv (risk g) t := by
  simp [objective,localWeights,localTests,Test.value,weighted_one,add_comm]

theorem local_bound {g : ℝ → ℝ} (hg : Estimator g) {t : ℝ}
    (hm : IsLocalMin (risk g) t) (s α : ℝ) :
    deriv (risk g) t = 0 ∧
    sInf {r : EReal | ∃ f : ℝ → ℝ, Estimator f ∧
      r = (↑(risk f s + α * deriv (risk f) t) : EReal)} =
      lower (localTests s t) (localWeights α) ∧
    lower (localTests s t) (localWeights α) ≤ (risk g s : EReal) := by
  have hd := (hg.risk_diff t).deriv.trans (hm.hasDerivAt_eq_zero (hg.risk_diff t))
  refine ⟨hd,?_,?_⟩
  · simpa only [prices,local_objective] using infimum (localTests s t) (localWeights α)
  rw [←infimum]
  exact sInf_le ⟨g,hg,by rw [local_objective,hd,mul_zero,add_zero]⟩

#print axioms weighted_one
#print axioms local_bound
end MainPaper.Gaussian
