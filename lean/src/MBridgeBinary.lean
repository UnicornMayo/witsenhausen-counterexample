import MBridgeMinimum
import MBridgeBinaryTest
import MBridgeBinarySeparation
import MBridgeBinaryBSech

/-! The main-text Gaussian risk comparisons, Lemmas 4.4–4.6.
The modules MBridgeBinaryB* are copies of the Gaussian pair and weight
lemmas in the local independent audit release, with renamed module imports.
The following statements give the exact unit-exponent specialization and
its domain, including both equality boundaries. -/
noncomputable section
namespace MainPaper.TwoActions
open MeasureTheory Real Set AppendixA AppendixB AppendixB.Binary
set_option maxHeartbeats 1600000

variable {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
def parameters : Params := ⟨c₁,c₂,1,1,h₁,h₂,one_pos,one_pos⟩

def region (c₁ c₂ : ℝ) : Set (ℝ × ℝ) :=
  {v | 0 < v.1 ∧ max (c₁*exp (-v.2)) (c₂*exp v.2) ≤ exp (v.1/4)}

theorem side_one (c q s : ℝ) : side c 1 q s ↔ c*exp s ≤ exp (q/4) := by
  have h : (2*(1:ℝ)-1)*(c*exp (-(2*1-1)*q/(4*1)))*exp s =
      c*exp s / exp (q/4) := by
    rw [show -(2*(1:ℝ)-1)*q/(4*1) = -(q/4) by ring,exp_neg,div_eq_mul_inv]
    ring
  rw [side,h,div_le_iff₀ (exp_pos _),one_mul]

theorem domain (q L : ℝ) :
    Domain (parameters h₁ h₂) q L ↔ (q,L) ∈ region c₁ c₂ := by
  simp only [Domain,parameters,side_one,region,mem_ofPred_eq,max_le_iff]

theorem density (c y : ℝ) : ell c 1 y = phi y / (1+c*exp (-y^2)) := by
  simp [ell]

theorem binary_comparison :
    ConcaveOn ℝ (region c₁ c₂) (fun v => F (parameters h₁ h₂) v.1 v.2) ∧
    ∀ L : ℝ, StrictMonoOn (fun q => F (parameters h₁ h₂) q L)
      {q | (q,L) ∈ region c₁ c₂} := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨q,L⟩ hx ⟨r,M⟩ hy a b ha hb hab
    exact (domain h₁ h₂ _ _).mp (domain_convex ((domain h₁ h₂ q L).mpr hx)
      ((domain h₁ h₂ r M).mpr hy) ha hb hab)
  · rintro ⟨q,L⟩ hx ⟨r,M⟩ hy a b ha hb hab
    exact concave ((domain h₁ h₂ q L).mpr hx) ((domain h₁ h₂ r M).mpr hy) ha hb hab
  intro L q hx r _ hqr
  exact increasing ((domain h₁ h₂ q L).mpr hx) hqr

theorem weight_change {d : ℝ} (hd : 0 < d) (L : ℝ) :
    exp (L/2 - L^2/(2*(d^2+4))) * PairSupport.f d 0 ≤ PairSupport.f d L := by
  simpa only [PairSupport.f,exp_zero] using Sech.weight_change hd L

theorem convolution {d κ L : ℝ} {ψ : ℝ → ℝ}
    (hd : 0 < d) (hκ : 0 < κ) (hp : ∀ x, 0 < ψ x) (he : ∀ x, ψ (-x) = ψ x)
    (h1 : Differentiable ℝ (fun x => log (ψ x)))
    (h2 : Differentiable ℝ (deriv (fun x => log (ψ x))))
    (hl : ∀ x, -κ ≤ deriv (deriv (fun y => log (ψ y))) x)
    (hi : Integrable (Weight.integrand ψ d L) volume) :
    Integrable (Weight.integrand ψ d 0) volume ∧
      exp (-L^2/(2*(d^2+1/κ))) * Weight.Z ψ d 0 ≤ Weight.Z ψ d L :=
  Weight.change_with_integrable hκ hd hp he (fun x => (h1 x).hasDerivAt)
    (fun x => (h2 x).hasDerivAt) hl hi

#print axioms minimum
#print axioms minimum_extended
#print axioms unmasked
#print axioms PairSupport.formula
#print axioms PairSupport.minimum
#print axioms PairSupport.reduced_concave
#print axioms PairSupport.concave
#print axioms binary_comparison
#print axioms one_test
#print axioms one_test_equal
#print axioms weight_change
#print axioms convolution
#print axioms Weight.gaussian_eq
#print axioms MainPaper.Separation.second
#print axioms MainPaper.Separation.comparison
#print axioms MainPaper.Separation.Criteria.separation_test
#print axioms MainPaper.Separation.Criteria.minima
#print axioms MainPaper.Separation.Criteria.components
#print axioms MainPaper.Gaussian.local_bound
end MainPaper.TwoActions
