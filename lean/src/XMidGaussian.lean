import XMidLaw
import ESpacingLaw

/-! Identification with the concrete radius and the functions used
by the numerical lower bound. -/
noncomputable section
namespace WitsExt
open Set AppendixE
set_option maxHeartbeats 1500000

theorem benchmark_law : (∃! d : ℝ → ℝ, Ref.MidpointLaw d) ∧
    (∀ m, Ref.ref (-m) = Ref.ref m) ∧ StrictConvexOn ℝ univ Ref.ref ∧
    (∀ x y, |Ref.ref x-Ref.ref y| ≤ 10/106*|x-y|) := by
  have h := benchmark.spacing_law
  unfold Ref.MidpointLaw
  unfold Radius.MidpointLaw at h
  rwa [benchmark_succ,benchmark_ref,show 2*benchmark.κ = 10/106 by
    change (2:ℝ)*(5/106)=10/106; norm_num] at h

#print axioms benchmark_law
#print axioms benchmark_comparison
end WitsExt
