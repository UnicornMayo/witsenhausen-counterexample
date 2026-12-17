import DShortDerivative

/-! The three strict comparisons as derivatives of the risk function,
at an arbitrary stationary center. -/
noncomputable section
namespace AppendixD
open AppendixA Set
set_option maxHeartbeats 1000000

theorem contact_claim {g : ℝ → ℝ} {m : ℝ} (hg : Estimator g)
    (hm : deriv (risk g) m = 0) (hp : risk g m ≤ 0.17) :
    (∀ t ∈ Ioc (0:ℝ) 0.59,
      0.5223+3.68*(0.17-risk g m) < deriv (risk g) (m+t)/t) ∧
    (∀ t ∈ Icc (0.59:ℝ) 1.10, 0.308 < deriv (risk g) (m+t)) ∧
    0.4226 < deriv (risk g) (m+1.10) := by
  have hh : deriv (risk g) = AppendixA.slope g :=
    funext fun x => (hg.risk_diff x).deriv
  rw [hh] at hm ⊢
  exact ⟨fun _ ht => risk_derivative hg hm hp ht.1 ht.2,
    fun _ ht => risk_derivative_middle hg hm hp ht.1 ht.2,
    risk_derivative_endpoint hg hm hp⟩

#print axioms contact_claim
end AppendixD
