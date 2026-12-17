import ASubstitution
import AIntegrate
import AFree

/-! The logarithmic integral and scalar substitution suffice for the full
weighted translation bound. The paired estimate applies on all of ℝ. -/
noncomputable section
namespace AppendixA.Substitution
open Real MeasureTheory Set
set_option maxHeartbeats 2000000
variable {t : ℝ}

lemma mass_eq (ht : 0 < t) : mass t = Stationary.W (r t) (K t) := by
  funext y
  unfold mass Stationary.W Stationary.M phi M K
  rw [show 2*(r t-y^2/2) = (5-y^2) - (log t+log t) by unfold r; ring,
    exp_sub (5-y^2) (log t+log t),exp_add,exp_log ht,← sq]

theorem weighted_mass (ht : 0 < t) (hu : t ≤ 0.46) :
    Integrable (mass t) volume ∧ 1.068*coeff t*(∫ y, mass t y) ≤ t*D t := by
  have ha : 0 ≤ r t-K t := by linarith only [gap ht]
  obtain ⟨hi,hg⟩ := LogIntegral.gaussian ha (r_lower ht hu)
  rw [mass_eq ht]
  have hb := coeff_pos t ht hu
  refine ⟨hi,(mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1.068*coeff t)).trans ?_⟩
  rw [show exp (-r t) = t*exp (-5/2) by
    rw [show -r t = log t+ -5/2 by unfold r; ring,exp_add,exp_log ht]]
  convert product ht hu using 1
  · rfl
  · ring

theorem combined_loss (ht : 0 < t) (hu : t ≤ 0.46) :
    Integrable (fun y => (U t y)^2 / denom mask (coeff t) t y * phi y) volume ∧
    loss mask (coeff t) t ≤ 0.52*t := by
  obtain ⟨hi,hw⟩ := weighted_mass ht hu
  obtain ⟨hi',hl⟩ := loss_control ht hu hi (free_integrable ht hu)
  have hn : 0 ≤ ∫ y, mass t y := by
    apply integral_nonneg
    intro y
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by unfold phi; positivity)) (Pair.M_pos ht y).le
  refine ⟨hi',?_⟩
  unfold D at hw
  linarith only [hw,hl,free_bound ht hu,mul_nonneg (coeff_pos t ht hu).le hn]

#print axioms weighted_mass
#print axioms combined_loss
end AppendixA.Substitution
