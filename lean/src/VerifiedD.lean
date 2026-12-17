import DRay
import DRepresentative
import DShortContact
import DSlopeStrict
import DOverlapExtended
import DScoreSharp

/-! Public statements for the standalone Appendix D proof.
The combined application discharges Location from the cost bound. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB MeasureTheory Set
variable {S g : ℝ → ℝ} {m x z : ℝ}

/-- All decisions at points already minimizing are preserved. -/
def Version (S T g : ℝ → ℝ) :=
  StrictMono T ∧ T =ᵐ[Bayes.source] S ∧ Bayes.fit Bayes.source T = g ∧
  (∀ x, Minimum g x (S x) → T x = S x) ∧ Force.Optimal T g ∧ Response T g

/-- The fitted-estimator statement without an implicit smoothness or
pointwise best-response premise. -/
theorem verified (hs : Measurable S) (ho : Force.Optimal S (Bayes.fit Bayes.source S))
    (hw : Location (Bayes.fit Bayes.source S)) :
    ∃ T : ℝ → ℝ, Version S T (Bayes.fit Bayes.source S) ∧
      (∃ m, Center (Bayes.fit Bayes.source S) m ∧ |m| < 3.50) ∧
      ∀ m, Center (Bayes.fit Bayes.source S) m → |m| < 3.50 →
        Continued T (Bayes.fit Bayes.source S) m := by
  obtain ⟨T,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := appendix_d hs ho hw
  exact ⟨T,⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,h₇⟩

theorem all_representatives (hs : Measurable S)
    (ho : Force.Optimal S (Bayes.fit Bayes.source S))
    (hw : Location (Bayes.fit Bayes.source S)) {T : ℝ → ℝ}
    (he : T =ᵐ[Bayes.source] S) (hb : ∀ x, Minimum (Bayes.fit Bayes.source S) x (T x))
    (hc : Center (Bayes.fit Bayes.source S) m) (hm : |m| < 3.50) :
    Continued T (Bayes.fit Bayes.source S) m := by
  have ht : StrictMono T := fun x y h => action_order (Bayes.fitted_source hs).regular (hb x) (hb y) h
  have hh := Bayes.fit_congr ht.monotone.measurable hs he
  have hr : Response T (Bayes.fit Bayes.source S) :=
    response ht.monotone.measurable (congrFun hh.symm) hb
  exact continuation hr (ho.congr he.symm) hw hc hm

/-- Direct interface to the last group, including both tail alternatives
used in the subsequent lower bound. -/
theorem terminal_estimate (h : Last S g m x z) :
    ∀ X, x < X → z+3.80 < S X ∧
      (z < 17 → risk g (S X) < 0.17 →
        0.04*(max 0 (7.93-(X-z)))^2 ≤ cost g X (S X)) :=
  fun X hX => ⟨h.discarded X hX,fun hz => h.failed hz X hX⟩

#print axioms verified
#print axioms all_representatives
#print axioms terminal_estimate
end AppendixD
