import VerifiedABCDE
import ESpaceResult
import EEndContinuation
import EEndHessian
import ERankIdentity
import ERank
import ECubic
import EExpansion
import FBridge
import FSpreadExact
import FEvTranslation
import FChebGrid
import FTailCommon

/-! Combined A–F entry point. The two forms of the recurrence estimate
are stated together, then specialized to the actual scalar and bivariate
exponential series used in the Gaussian integrals. -/
noncomputable section
namespace AppendixF
open Real AppendixE.Series AppendixE.Series.Thermal

def Tail.Both (v : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (a/(n+1:ℝ)+b/(n+1:ℝ) < 1 →
      Tail.Concludes v n (a/(n+1:ℝ)) (b/(n+1:ℝ))) ∧
    ∀ k : ℕ, U a n k + Tail.beta b n k < 1 →
      Tail.Concludes (Tail.moments v k) n (U a n k) (Tail.beta b n k)

theorem common_tail {v : ℕ → ℝ} {a b : ℝ} (h : Tail.Rec v a b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : Tail.Both v a b :=
  fun _ hn => ⟨Tail.plain h ha hb hn,fun _ => Tail.with_moments h ha hb hn⟩

theorem scalar_tails (a b : ℝ) :
    Tail.Both (fun j => |P a b j|) |a| |b| :=
  common_tail (Tail.scalar a b) (abs_nonneg _) (abs_nonneg _)

theorem coefficient_tails (a b : Cheb.Coeff) :
    Tail.Both (fun j => Cheb.size (Cheb.expansion a b j)) (Cheb.size a) (Cheb.size b) :=
  common_tail (Cheb.expansion_rec a b) (Cheb.size_nonneg _) (Cheb.size_nonneg _)

#print axioms Mix.refitting
#print axioms Mix.kernel_iff
#print axioms Post.polynomial_identity
#print axioms Post.polynomial_bound_unshifted
#print axioms Spread.limiting_identity
#print axioms Spread.refit_bound
#print axioms Spread.score_tail
#print axioms Even.expansion
#print axioms Even.error_bound
#print axioms Even.shift
#print axioms Even.translation_15_76
#print axioms scalar_tails
#print axioms coefficient_tails
end AppendixF
